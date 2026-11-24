import PhysicalPnp.TourSwitchTranslationWork
import PhysicalPnp.TourSwitchMerge

/-! Try one arbitrary first permutation from a pair of supplied dense lane
tables. For the signed affine suffix, one original flag history per reachable
residue suffices. Orbit tests are performed only for reachable residues. -/
namespace PhysicalPnp.TourSwitchTranslationExceptional

open TourSwitchTranslation (Lane Layer Motion Bank Chosen)
open TourSwitchMerge (Table Stores check)

abbrev Witness := Bool × List Bool
abbrev Ticket (s : ℕ) := Bool × Lane s
abbrev Tables (s : ℕ) := Table (s+1) × Table (s+1)

structure Result where
  value : Option Witness
  tests : ℕ
  work : ℕ

def tickets (s : ℕ) : List (Ticket s) :=
  [false,true].flatMap (fun f => (List.finRange (s+1)).map (f,·))

theorem ticket_mem (q : Ticket s) : q∈tickets s := by
  obtain ⟨f,r⟩ := q; cases f <;> simp [tickets]

@[simp] theorem ticket_count (s : ℕ) : (tickets s).length=2*(s+1) := by simp [tickets]; omega

def select (ts : Tables s) (first : Bool) := if first then ts.2 else ts.1

def successor (v : Table (s+1)) (t : Motion s) : Table (s+1) :=
  Vector.ofFn (fun i => t.perm (v.get i))

theorem successor_stores (v : Table (s+1)) (t : Motion s) (p : Equiv.Perm (Lane s))
    (stored : Stores v p) : Stores (successor v t) (t.perm*p) := by
  intro i
  change (successor v t).get i = t.perm (p i)
  calc (successor v t).get i = t.perm (v.get i) := by simp [successor,Vector.get]
       _ = _ := congrArg t.perm (stored i)

def trial (ts : Tables s) (B : Bank s) (q : Ticket s) : Result :=
  match B.get q.2 with
  | none => ⟨none,0,5⟩
  | some fs =>
    let t : Motion s := ⟨B.negative,q.2⟩
    let run := check (successor (select ts q.1) t)
    ⟨if run.value then some (q.1,fs) else none,1,run.work+14*(s+1)+9⟩

theorem trial_iff (ts : Tables s) (p : Bool→Equiv.Perm (Lane s)) (hp : ∀f, Stores (select ts f) (p f))
    (B : Bank s) (q : Ticket s) (w : Witness) : (trial ts B q).value=some w ↔
    w.1=q.1 ∧ B.get q.2=some w.2 ∧ ((Motion.mk B.negative q.2).perm*p q.1).IsCycleOn Set.univ := by
  cases h : B.get q.2 with
  | none => simp [trial,h]
  | some fs =>
    let t : Motion s := ⟨B.negative,q.2⟩
    let v := successor (select ts q.1) t
    have criterion := TourSwitchMerge.check_spec v (t.perm*p q.1) (successor_stores _ _ _ (hp _))
    obtain ⟨f,bs⟩ := w
    cases mark : (check v).value with
    | false =>
      have no : ¬(t.perm*p q.1).IsCycleOn Set.univ := fun tour => by simpa [mark] using criterion.2 tour
      simp only [trial,h]
      change (if (check v).value then _ else _)=some (f,bs) ↔ _ ∧ _ ∧ (t.perm*p q.1).IsCycleOn _
      simp [mark,no]
    | true =>
      have yes := criterion.1 mark
      simp only [trial,h]
      change (if (check v).value then _ else _)=some (f,bs) ↔ _ ∧ _ ∧ (t.perm*p q.1).IsCycleOn _
      simp [mark,yes,eq_comm]

def scan (ts : Tables s) (B : Bank s) : List (Ticket s) → Result
  | [] => ⟨none,0,1⟩
  | q::qs =>
    let one := trial ts B q
    match one.value with
    | some w => ⟨some w,one.tests,one.work+3⟩
    | none =>
      let rest := scan ts B qs
      ⟨rest.value,one.tests+rest.tests,one.work+rest.work+4⟩

private theorem scan_from (ts : Tables s) (B : Bank s) (qs : List (Ticket s)) (w : Witness)
    (hit : (scan ts B qs).value=some w) : ∃q∈qs,(trial ts B q).value=some w := by
  induction qs with
  | nil => contradiction
  | cons q qs ih =>
    cases h : (trial ts B q).value with
    | some a =>
      have eq : a=w := Option.some.inj (by simpa [scan,h] using hit)
      exact ⟨q,List.mem_cons_self,eq ▸ h⟩
    | none =>
      obtain ⟨k,mem,yes⟩ := ih (by simpa [scan,h] using hit)
      exact ⟨k,List.mem_cons_of_mem _ mem,yes⟩

private theorem scan_finds (ts : Tables s) (B : Bank s) (qs : List (Ticket s)) (q : Ticket s) (w : Witness)
    (mem : q∈qs) (hit : (trial ts B q).value=some w) : (scan ts B qs).value.isSome=true := by
  induction qs with
  | nil => simp at mem
  | cons k qs ih =>
    cases hk : (trial ts B k).value with
    | some a => simp [scan,hk]
    | none =>
      rcases List.mem_cons.mp mem with eq|tail
      · subst k; simp [hk] at hit
      · simpa [scan,hk] using ih tail

def report (ts : Bool→Table (s+1)) (cs : List (Layer s)) : Result :=
  let inputs : Tables s := (ts false,ts true)
  let built := TourSwitchTranslation.tableReport cs
  let job := scan inputs built.value (tickets s)
  ⟨job.value,job.tests,built.work+job.work+10*(s+1)+9⟩

def solve (ts : Bool→Table (s+1)) (cs : List (Layer s)) := (report ts cs).value

private theorem packed (ts : Bool→Table (s+1)) (p : Bool→Equiv.Perm (Lane s)) (hp : ∀ f,Stores (ts f) (p f))
    (f : Bool) : Stores (select (ts false,ts true) f) (p f) := by cases f <;> exact hp _

theorem sound (ts : Bool→Table (s+1)) (p : Bool→Equiv.Perm (Lane s)) (hp : ∀f, Stores (ts f) (p f))
    (cs : List (Layer s)) (w : Witness) (hit : solve ts cs=some w) :
    ∃t, Chosen cs w.2 t ∧ (t.perm*p w.1).IsCycleOn Set.univ := by
  unfold solve report at hit
  dsimp only at hit
  rw [TourSwitchTranslation.tableReport_value] at hit
  obtain ⟨q,_,tested⟩ := scan_from _ _ _ _ hit
  obtain ⟨first,at_,tour⟩ := (trial_iff _ p (packed ts p hp) _ q w).1 tested
  exact ⟨_,TourSwitchTranslation.stored _ _ _ at_,first.symm ▸ tour⟩

theorem complete (ts : Bool→Table (s+1)) (p : Bool→Equiv.Perm (Lane s)) (hp : ∀f, Stores (ts f) (p f))
    (cs : List (Layer s)) : (solve ts cs).isSome=true ↔
      ∃ (f : Bool) (fs : List Bool) (t : Motion s), Chosen cs fs t ∧ (t.perm*p f).IsCycleOn Set.univ := by
  constructor
  · intro yes
    obtain ⟨w,hit⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨w.1,w.2,sound ts p hp cs w hit⟩
  · rintro ⟨f,fs,t,chosen,tour⟩
    obtain ⟨neg,bs,stored⟩ := TourSwitchTranslation.represented chosen
    unfold solve report
    dsimp only
    rw [TourSwitchTranslation.tableReport_value]
    apply scan_finds _ _ _ (f,t.offset) (f,bs) (ticket_mem _)
    apply (trial_iff _ p (packed ts p hp) _ _ _).2
    exact ⟨rfl,stored,by simpa only [neg] using tour⟩

end PhysicalPnp.TourSwitchTranslationExceptional
