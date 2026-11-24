import PhysicalPnp.ClauseSparseEliminateSize

/-! A public pivot order is traversed once, storing the positive residuals
of each accepted elimination. Reconstruction reads those frames backwards.
The dense interface materializes the recovered bit vector and checks the
original CNF. -/
namespace PhysicalPnp.ClauseSparseEliminate
open Std.Sat (CNF)
variable {α : Type*} [DecidableEq α]

abbrev Frame (α : Type*) := α × CNF α
structure Pass (α : Type*) where
  residual : CNF α
  frames : List (Frame α)

def sweep : List α → CNF α → Pass α
  | [], F => ⟨F,[]⟩
  | u::us,F => match step F u with
    | none => sweep us F
    | some m => let q := sweep us m.residual
                ⟨q.residual, (u,m.positive)::q.frames⟩

def restore : List (Frame α) → (α→Bool) → (α→Bool)
  | [], x => x
  | (u,ps)::fs, x =>
      let y := restore fs x
      Function.update y u (!(ps.eval y))

theorem restore_sweep (us : List α) (F : CNF α) (x : α→Bool) :
    F.eval (restore (sweep us F).frames x) = (sweep us F).residual.eval x := by
  induction us generalizing F with
  | nil => rfl
  | cons u us ih =>
    cases hit : step F u with
    | none => simpa [sweep,hit] using ih F
    | some m =>
      simpa only [sweep,hit,restore,restoreBit] using
        (restore_eval hit (restore (sweep us m.residual).frames x)).trans (ih m.residual)

theorem project_sweep (us : List α) (F : CNF α) (x : α→Bool) (model : F.eval x=true) :
    (sweep us F).residual.eval x=true := by
  induction us generalizing F with
  | nil => exact model
  | cons u us ih =>
    cases hit : step F u with
    | none => simpa [sweep,hit] using ih F model
    | some m => simpa [sweep,hit] using ih m.residual (project hit x model)

theorem sweep_equisat (us : List α) (F : CNF α) :
    (∃ x, F.eval x=true) ↔ ∃ x, (sweep us F).residual.eval x=true := by
  constructor
  · rintro ⟨x,h⟩; exact ⟨x,project_sweep us F x h⟩
  · rintro ⟨x,h⟩; exact ⟨_,(restore_sweep us F x).trans h⟩

theorem sweep_bound (us : List α) (F : CNF α) (h : ℕ) (w : α×Bool→ℕ) :
    charge h w (sweep us F).residual ≤ charge h w F := by
  induction us generalizing F with
  | nil => rfl
  | cons u us ih =>
    cases hit : step F u with
    | none => simpa [sweep,hit] using ih F
    | some m => simpa [sweep,hit] using (ih m.residual).trans (size_bound hit h w)

theorem sweep_records (us : List α) (F : CNF α) : LocalCNF.records (sweep us F).residual ≤ LocalCNF.records F := by
  simpa only [records_eq] using sweep_bound us F 1 (fun _ => 1)

theorem frame_count (us : List α) (F : CNF α) : (sweep us F).frames.length ≤ us.length := by
  induction us generalizing F with
  | nil => rfl
  | cons u us ih =>
    cases hit : step F u with
    | none => simpa [sweep,hit] using (ih F).trans (Nat.le_succ _)
    | some m => simpa [sweep,hit] using ih m.residual

/-- Initially sparse signed occurrences stay sparse until the pivot is reached, in any order. -/
theorem clears (us : List α) (F : CNF α) (u : α) (listed : u∈us)
    (sparse : ∀ b, occurrences F u b ≤ 1) (b : Bool) : occurrences (sweep us F).residual u b=0 := by
  induction us generalizing F with
  | nil => simp at listed
  | cons v us ih =>
    cases hit : step F v with
    | none =>
      have later : u∈us := by
        rcases List.mem_cons.mp listed with eq | mem
        · subst v
          obtain ⟨m,ok⟩ := available F u ((rowCount_le ..).trans (sparse true)) ((rowCount_le ..).trans (sparse false))
          simp [hit] at ok
        · exact mem
      simpa [sweep,hit] using ih F later sparse
    | some m =>
      simp only [sweep,hit]
      rcases List.mem_cons.mp listed with rfl | mem
      · have bound := sweep_bound us m.residual 0 (weight (u,b))
        exact Nat.eq_zero_of_le_zero (bound.trans_eq (gone hit b))
      · exact ih m.residual mem (fun t => (occurrences_le hit u t).trans (sparse t))

/-- Sweep all dense input columns once. Extra sweeps may discover newly sparse columns. -/
def prepare (F : CNF (Fin n)) := sweep (List.finRange n) F

def restoreVector : List (Frame (Fin n)) → Vector Bool n → Vector Bool n
  | [], x => x
  | (u,ps)::fs, x =>
    let y := restoreVector fs x
    y.set u (!(ps.eval y.get))

private theorem set_get (w : Vector Bool n) (u : Fin n) (b : Bool) :
    (w.set u b).get = Function.update w.get u b := by
  funext j
  change (w.set u b)[j.val] = _
  by_cases eq : j=u
  · subst j; rw [Vector.getElem_set_self,Function.update_self]
  · have diff : j.val ≠ u.val := fun same => eq (Fin.ext same)
    rw [Vector.getElem_set_ne _ _ (Ne.symm diff), Function.update_of_ne eq]
    rfl

theorem restore_vector (fs : List (Frame (Fin n))) (x : Vector Bool n) :
    (restoreVector fs x).get = restore fs x.get := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨u,ps⟩ := f
    simp only [restoreVector,restore,set_get,ih]

/-- Validate the recovered witness on the public input. -/
def checked (F : CNF (Fin n)) (p : Pass (Fin n)) (x : Vector Bool n) : Option (Vector Bool n) :=
  let y := restoreVector p.frames x
  if F.eval y.get then some y else none

theorem checked_sound (F : CNF (Fin n)) (p : Pass (Fin n)) (x y : Vector Bool n)
    (hit : checked F p x=some y) : F.eval y.get=true := by
  unfold checked at hit
  dsimp only at hit
  split at hit
  · rename_i yes; cases hit; exact yes
  · contradiction

theorem checked_iff (us : List (Fin n)) (F : CNF (Fin n)) (x : Vector Bool n) :
    (checked F (sweep us F) x).isSome = (sweep us F).residual.eval x.get := by
  unfold checked
  dsimp only
  rw [restore_vector,restore_sweep]
  cases (sweep us F).residual.eval x.get <;> rfl

end PhysicalPnp.ClauseSparseEliminate
