import PhysicalPnp.WiringTripleRoutingMeter

/-! The preparer reads the three literal names of every source row, builds a
vector for each direction of the occurrence cycle, and uses those two vectors
to tabulate the two permutations and their inverses. Costs are indexed table,
list and finite-index arithmetic operations. Equality on identifiers has its
own supplied cost; the numeric specialization inspects binary digits. -/
namespace PhysicalPnp.WiringTripleRouting.Work
open SharingCircle (Triple Order)

variable {V : Type}

/-- Reading a stored permutation never invokes the specification permutation. -/
def stored (e : I≃Fin n) (p : Equiv.Perm I) (f b : Vector I n)
    (hf : ∀i,f.get (e i)=p i) (hb : ∀i,b.get (e i)=p.symm i) : Equiv.Perm I where
  toFun i := f.get (e i)
  invFun i := b.get (e i)
  left_inv i := by dsimp only; rw [hb,hf,Equiv.symm_apply_apply]
  right_inv i := by dsimp only; rw [hf,hb,Equiv.apply_symm_apply]

@[simp] theorem stored_eq (e : I≃Fin n) (p : Equiv.Perm I) (f b : Vector I n)
    (hf : ∀i,f.get (e i)=p i) (hb : ∀i,b.get (e i)=p.symm i) : stored e p f b hf hb=p :=
  Equiv.ext hf

def orbit [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct : ∀u v,(cmp u v).value=decide (u=v)) (name : Occ m→V) :
    Meter (Equiv.Perm (Occ m)) :=
  let os := occurrences m
  let table (rev : Bool) := gather (m*3) (fun i=>neighbor cmp name os rev (finProdFinEquiv.symm i))
  let f := table false
  let b := table true
  let p := stored finProdFinEquiv (next name) f.value b.value
    (by intro i; simp only [f,table,os,gather_value,Equiv.symm_apply_apply,neighbor_value cmp correct,Bool.false_eq_true,ite_false])
    (by intro i; simp only [b,table,os,gather_value,Equiv.symm_apply_apply,neighbor_value cmp correct,ite_true])
  ⟨p,f.work+b.work+6*(m*3)+2⟩

@[simp] theorem orbit_value [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct : ∀u v,(cmp u v).value=decide (u=v)) (name : Occ m→V) :
    (orbit cmp correct name).value=next name := by simp [orbit]

theorem orbit_work [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct : ∀u v,(cmp u v).value=decide (u=v)) (name : Occ m→V) (U : ℕ)
    (bound : ∀s t,(cmp (name s) (name t)).work≤U) :
    (orbit cmp correct name).work≤2*(m*3)*((U+12)*(m*3)+11)+6*(m*3)+4 := by
  have step (rev : Bool) := gather_work
    (fun i:Fin (m*3)=>neighbor cmp name (occurrences m) rev (finProdFinEquiv.symm i))
    ((U+12)*(m*3)+5) (fun _=>neighbor_work cmp correct name rev _ U bound)
  have a := step false
  have b := step true
  simp only [orbit]
  nlinarith only [a,b]

/-- Each column address uses a fixed product/sum index decoder, the two
three-colour tables and at most two cached occurrence-neighbour lookups. -/
def columnTable (q : Equiv.Perm (Occ m)) (c : Color) : Meter (Order (30*m)) :=
  let p := endpoint q c
  let f := gather (30*m) (fun i=>⟨p i,96⟩)
  let b := gather (30*m) (fun i=>⟨p.symm i,96⟩)
  ⟨stored (Equiv.refl _) p f.value b.value
    (by intro i; exact gather_value (fun i=>⟨p i,96⟩) i)
    (by intro i; exact gather_value (fun i=>⟨p.symm i,96⟩) i),
    f.work+b.work+1⟩

@[simp] theorem columnTable_value (q : Equiv.Perm (Occ m)) (c : Color) :
    (columnTable q c).value=endpoint q c := by simp [columnTable]

theorem columnTable_work (q : Equiv.Perm (Occ m)) (c : Color) :
    (columnTable q c).work≤2*(30*m)*102+3 := by
  have g (f : Order (30*m)) := gather_work (fun i=>⟨f i,96⟩) 96 (fun _=>Nat.le_refl _)
  have a := g (endpoint q c)
  have b := g (endpoint q c).symm
  simp only [columnTable]
  omega

private def keyReader (keys : Vector V (m*3)) (o : Occ m) := keys.get (finProdFinEquiv o)

private theorem keyReader_eq (F : List (Triple V)) : keyReader (nameTable F)=name F :=
  funext (nameTable_get F)

/-- Include the dense input row array, three key reads/writes per input
triple, both occurrence-neighbour tables and all four numbered output arrays. -/
def prepare [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct : ∀u v,(cmp u v).value=decide (u=v)) (F : List (Triple V)) :
    Meter (Order (30*F.length) × Order (30*F.length)) :=
  let keys := nameTable F
  let q := orbit cmp correct (keyReader keys)
  let a := columnTable q.value 1
  let b := columnTable q.value 2
  ⟨(a.value,b.value),32*(F.length+1)+q.work+a.work+b.work⟩

theorem prepare_value [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct : ∀u v,(cmp u v).value=decide (u=v)) (F : List (Triple V)) :
    (prepare cmp correct F).value=compile F := by
  unfold prepare
  dsimp only
  rw [keyReader_eq,orbit_value,columnTable_value,columnTable_value,compile_eq]

def budget (m U : ℕ) := 32*(m+1) + 2*(m*3)*((U+12)*(m*3)+11) + 6*(m*3) + 4*(30*m)*102 + 10

theorem budget_le (m U : ℕ) : budget m U≤20000*(m+1)^2*(U+1) := by
  unfold budget
  ring_nf
  omega

theorem prepare_work [DecidableEq V] (cmp : V→V→Meter Bool)
    (correct : ∀u v,(cmp u v).value=decide (u=v)) (F : List (Triple V)) (U : ℕ)
    (bound : ∀s t,(cmp (name F s) (name F t)).work≤U) :
    (prepare cmp correct F).work≤budget F.length U := by
  unfold prepare budget
  dsimp only
  rw [keyReader_eq,orbit_value]
  have q := orbit_work cmp correct (name F) U bound
  have a := columnTable_work (next (name F)) 1
  have b := columnTable_work (next (name F)) 2
  omega

def numbered (F : List (Triple ℕ)) := prepare numeric numeric_ok F

theorem numbered_value (F : List (Triple ℕ)) : (numbered F).value=(rail F,copy F) :=
  prepare_value numeric numeric_ok F

theorem numbered_work (F : List (Triple ℕ)) (B : ℕ)
    (bound : ∀s,(name F s).size≤B) : (numbered F).work≤budget F.length (8*(B+1)^2) :=
  prepare_work numeric numeric_ok F _ (fun s t=>numeric_work _ _ B (bound s) (bound t))

/-- Emit the original sharing-circle format from the prepared numeric tables. -/
def emitted (F : List (Triple ℕ)) : Word :=
  let schedule := (numbered F).value
  SharingCircle.word schedule.1 schedule.2

theorem emitted_eq (F : List (Triple ℕ)) : emitted F=word F := by
  unfold emitted
  rw [numbered_value]
  rfl

/-- When identifiers are supplied directly as binary strings, compare their bits
in-place. The empty string is also a valid name. -/
theorem string_work (F : List (Triple Word)) (B : ℕ)
    (bound : ∀s,(name F s).length≤B) : (prepare bits bits_ok F).work≤budget F.length (3*B+1) := by
  apply prepare_work
  intro s t
  have h := bits_work (name F s) (name F t)
  have cap := bound s
  omega

end PhysicalPnp.WiringTripleRouting.Work
