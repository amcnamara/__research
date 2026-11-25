import PhysicalPnp.MachineReduction

/-! A fixed single-head wrapper for a native decider. The output tag and the
simulated work symbol occupy one tape cell. The wrapper marks the origin and
the following square before running the guest, even when the input is empty. -/

namespace PhysicalPnp.NativeVerdictWord

open ConeLoader

inductive Tag | quiet | home | separator | answer (b : Bool)
  deriving DecidableEq, Fintype

abbrev Cell (a : ℕ) := Symbol a × Tag

inductive Mode (q : ℕ)
  | mark | separator | sim (i : Fin (q+1)) (negative : Bool) | back (answer negative : Bool)
  deriving Fintype

def phase (negative : Bool) : Control q → Mode q
  | .live i => .sim i negative
  | .halt b => .back b negative

/-- On leaving zero, the move itself determines which side to return from.
On reaching zero either stored direction suffices. -/
def side (negative : Bool) (tag : Tag) (d : Direction) : Bool :=
  if tag = .home then decide (d = .left) else negative

def observe : Tag → Mark
  | .separator => .delimiter
  | .answer b => .bit b
  | _ => .blank

def table (M : Machine) : Table (Mode M.extraStates) (Cell M.workSymbols) where
  start := .mark
  input m := (.inl m,.quiet)
  act
    | .mark,c => ⟨.right,.inl .separator,(c.1,.home)⟩
    | .separator,c => ⟨.left,.inl (.sim 0 false),(c.1,.separator)⟩
    | .sim i s,c =>
      let a := M.transition i c.1
      ⟨a.move,.inl (phase (side s c.2 a.move) a.control),(a.write,c.2)⟩
    | .back b s,c =>
      if c.2 = .home then ⟨.stay,.inr b,(c.1,.answer b)⟩
      else ⟨if s then .right else .left,.inl (.back b s),c⟩

/-- Explicit finite numberings make compilation executable for any numerical
transition table. The Boolean in each simulated state tracks its side of zero. -/
def modeIndex (q : ℕ) : Mode q ≃ Fin (2+((q+1)*2+2*2)) :=
  let tags : Mode q ≃ Bool ⊕ ((Fin (q+1) × Bool) ⊕ (Bool × Bool)) :=
    ⟨fun | .mark => .inl false | .separator => .inl true
         | .sim i s => .inr (.inl (i,s)) | .back b s => .inr (.inr (b,s)),
     fun | .inl false => .mark | .inl true => .separator
         | .inr (.inl (i,s)) => .sim i s | .inr (.inr (b,s)) => .back b s,
     fun q=>by cases q <;> rfl,
     fun q=>by rcases q with (b | (⟨i,s⟩ | ⟨b,s⟩)); cases b <;> rfl; rfl; rfl⟩
  let sim := ((Equiv.refl (Fin (q+1))).prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  let back := (finTwoEquiv.symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv
  tags.trans ((finTwoEquiv.symm.sumCongr ((sim.sumCongr back).trans finSumFinEquiv)).trans finSumFinEquiv)

def tagIndex : Tag ≃ Fin 5 :=
  let tags : Tag ≃ Fin 1 ⊕ Mark :=
    ⟨fun | .quiet => .inl 0 | .home => .inr .blank
         | .separator => .inr .delimiter | .answer b => .inr (.bit b),
     fun | .inl _ => .quiet | .inr .blank => .home
         | .inr .delimiter => .separator | .inr (.bit b) => .answer b,
     fun q=>by cases q <;> rfl,
     fun q=>by
       rcases q with i|m
       · have h : i=0 := Subsingleton.elim _ _
         subst i; rfl
       · cases m <;> rfl⟩
  tags.trans (((Equiv.refl (Fin 1)).sumCongr markIndex).trans finSumFinEquiv)

def cellIndex (a : ℕ) : Cell a ≃ Fin ((4+a)*5) :=
  ((symbolIndex a).prodCongr tagIndex).trans finProdFinEquiv

def machine (M : Machine) : Machine := (table M).machine (modeIndex _) (cellIndex _)

open private readSymbol from PhysicalPnp.ConeLoaderTable

/-- A fixed finite decoding exposes the output tag; unvisited raw cells
decode to blank. -/
def output (M : Machine) (a : Symbol (machine M).workSymbols) : Mark :=
  observe ((readSymbol (table M) (cellIndex _) a).2)

@[simp] theorem output_input (M : Machine) (m : Mark) : output M (.inl m)=.blank := rfl

def stamp (j : ℤ) : Tag :=
  if j=0 then .home else if j=1 then .separator else .quiet

def mem (w : ℤ → Symbol a) (j : ℤ) : Cell a := (w j,stamp j)

def lifted (M : Machine) (s : Bool) (c : M.Config) :
    Frame (Mode M.extraStates) (Cell M.workSymbols) :=
  ⟨c.pos,.inl (phase s c.control),mem c.tape⟩

def Located (negative : Bool) (z : ℤ) : Prop :=
  (z<0 → negative=true) ∧ (0<z → negative=false)

theorem stamp_home (j : ℤ) : stamp j = .home ↔ j=0 := by
  by_cases hz : j=0 <;> by_cases ho : j=1 <;> simp [stamp,hz,ho]

private theorem side_located (d : Direction) {s : Bool} {z : ℤ} (h : Located s z) :
    Located (side s (stamp z) d) (z+d.offset) := by
  by_cases hz : z=0
  · subst z; cases d <;> simp [Located,side,stamp,Direction.offset]
  have away := (stamp_home z).not.mpr hz
  simp only [side,if_neg away,Located]
  cases d <;> simp only [Direction.offset] <;> constructor <;> intro sign
  all_goals first | exact h.1 (by omega) | exact h.2 (by omega)

private theorem boot (M : Machine) (x : Word) :
    (table M).run ((table M).initial x) 2 = lifted M false (M.initial x []) := by
  simp only [Table.run,Table.step,Table.initial,table,lifted,Machine.initial,phase,Direction.offset,
    zero_add,Int.reduceNeg,Int.reduceAdd]
  congr 1
  funext j
  by_cases hz : j=0 <;> by_cases ho : j=1 <;>
    simp [mem,stamp,Function.update_apply,hz,ho,Function.comp_def]

private theorem simulate (M : Machine) (s : Bool) (c : M.Config) {i : Fin (M.extraStates+1)}
    (live : c.control=.live i) :
    (table M).step (lifted M s c) =
      lifted M (side s (stamp c.pos) (M.transition i (c.tape c.pos)).move) (M.step c) := by
  cases c with | mk p q w =>
    change q=.live i at live
    subst q
    simp only [Table.step,lifted,phase,table,mem,Machine.step,Machine.action]
    congr 1
    funext j
    by_cases h : j=p <;> simp [mem,Function.update_apply,h]

/-- The two setup moves preserve the simulated input. Each live transition
then costs one ordinary step and keeps the return direction in finite control. -/
theorem simulation (M : Machine) (x : Word) (k : ℕ)
    (before : ∀j<k, ∃i,(M.run (M.initial x []) j).control=.live i) :
    ∃s, Located s (M.run (M.initial x []) k).pos ∧
      (table M).run ((table M).initial x) (2+k) = lifted M s (M.run (M.initial x []) k) := by
  induction k with
  | zero => exact ⟨false,by simp [Located,Machine.run,Machine.initial],boot M x⟩
  | succ k ih =>
    obtain ⟨i,hi⟩ := before k (by omega)
    obtain ⟨s,hs,hr⟩ := ih (fun j hj=>before j (by omega))
    let c := M.run (M.initial x []) k
    change c.control=.live i at hi
    refine ⟨side s (stamp c.pos) (M.transition i (c.tape c.pos)).move,?_,?_⟩
    · change Located _ (M.step c).pos
      simpa only [Machine.step,hi,Machine.action] using
        side_located (M.transition i (c.tape c.pos)).move hs
    · change (table M).step ((table M).run _ (2+k))=_
      rw [hr,simulate M s c hi]
      rfl

end PhysicalPnp.NativeVerdictWord
