import PhysicalPnp.TourSwitchLayers

/-! A cyclic program counter implements repeated uses of the same Boolean
control with one optional permutation per input bit. Its optional tables
have disjoint time slices, so they commute even when the instructions in the
program do not. A separate fixed permutation advances the counter. -/
namespace PhysicalPnp.TourSwitchFlagClock

open Equiv Equiv.Perm TourSwitchLayers
variable {α : Type*}

inductive Instruction (k : ℕ) (α : Type*) where
  | fixed (p : Perm α)
  | offer (i : Fin k) (p : Perm α)

def Instruction.eval (f : Fin k → Bool) : Instruction k α → Perm α
  | .fixed p => p
  | .offer i p => if f i then p else 1

def Instruction.base : Instruction k α → Perm α
  | .fixed p => p
  | .offer _ _ => 1

def Instruction.pulse (st : Instruction k α) (i : Fin k) : Perm α :=
  match st with
  | .fixed _ => 1
  | .offer j p => if j=i then p else 1

def Instruction.enabled (f : Fin k → Bool) : Instruction k α → Perm α
  | .fixed _ => 1
  | .offer i p => if f i then p else 1

def selected (ps : Fin k → Perm α) (f : Fin k → Bool) : Perm α :=
  runList (List.ofFn fun i => if f i then ps i else 1)

/-- One optional table for a control bit, affecting every instruction
bearing its name in a single selection. -/
def item (program : Fin (t+1) → Instruction k α) (i : Fin k) : Perm (Fin (t+1) × α) :=
  (Equiv.refl (Fin (t+1))).prodShear (fun j => (program j).pulse i)

theorem item_apply (program : Fin (t+1) → Instruction k α) (i j) (x : α) :
    item program i (j,x) = (j,(program j).pulse i x) := rfl

theorem items_commute (program : Fin (t+1) → Instruction k α) (i j : Fin k) :
    Commute (item program i) (item program j) := by
  apply Equiv.ext
  rintro ⟨h,x⟩
  simp only [mul_apply,item_apply,Prod.mk.injEq,true_and]
  cases hst : program h with
  | fixed => simp [Instruction.pulse]
  | offer z g =>
    simp only [Instruction.pulse]
    split <;> split <;> simp

private theorem one (program : Fin (t+1) → Instruction k α) (i j) (f : Fin k → Bool) (x : α) :
    (if f i then item program i else 1) (j,x) = (j,(if f i then (program j).pulse i else 1) x) := by
  cases f i <;> rfl

private theorem scan (program : Fin (t+1) → Instruction k α) (f : Fin k → Bool)
    (keys : List (Fin k)) (distinct : keys.Nodup) (j) (x : α) :
    runList (keys.map (fun i => if f i then item program i else 1)) (j,x) =
      (j,(program j).enabled (fun i => decide (i∈keys) && f i) x) := by
  induction keys generalizing x with
  | nil => cases h : program j <;> simp [runList,Instruction.enabled]
  | cons i ks ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons,runList,mul_apply,one,ih tail]
    cases h : program j with
    | fixed => cases f i <;> simp [Instruction.pulse,Instruction.enabled]
    | offer z g =>
      by_cases same : z=i
      · subst z; cases hh : f i <;> simp [Instruction.pulse,Instruction.enabled,fresh,hh]
      · cases hh : f i <;> simp [Instruction.pulse,Instruction.enabled,same,hh]

theorem selected_apply (program : Fin (t+1) → Instruction k α) (f : Fin k → Bool) (j) (x : α) :
    selected (item program) f (j,x) = (j,(program j).enabled f x) := by
  simpa [selected,List.ofFn_eq_map] using scan program f (List.finRange k) (List.nodup_finRange k) j x

def clock (program : Fin (t+1) → Instruction k α) : Perm (Fin (t+1) × α) :=
  lift (fun j => (program j).base)

theorem clock_selected (program : Fin (t+1) → Instruction k α) (f : Fin k → Bool) :
    clock program * selected (item program) f = lift (fun j => (program j).eval f) := by
  apply Equiv.ext
  rintro ⟨j,x⟩
  rw [mul_apply,selected_apply]
  change (finRotate _ j,(program j).base ((program j).enabled f x)) =
    (finRotate _ j,(program j).eval f x)
  cases h : program j with
  | fixed => rfl
  | offer z g => cases hz : f z <;> simp [Instruction.eval,Instruction.base,Instruction.enabled,hz]

theorem tour_iff [Fintype α] (program : Fin (t+1) → Instruction k α) (f : Fin k → Bool) :
    (clock program * selected (item program) f).IsCycleOn Set.univ ↔
      (runList (List.ofFn (fun j => (program j).eval f))).IsCycleOn Set.univ := by
  rw [clock_selected,TourSwitchLayers.tour_iff,lap_list]

end PhysicalPnp.TourSwitchFlagClock
