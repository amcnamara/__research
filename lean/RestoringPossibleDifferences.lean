import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Data.ZMod.Basic

/- Restore all possible first disagreements without changing any
   character value on the subspace where all pivots agree. -/
namespace RestoringPossibleDifferences

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]

def restore : List ((V →ₗ[ZMod 2] ZMod 2) × V) →
    (V →ₗ[ZMod 2] ZMod 2) → (V →ₗ[ZMod 2] ZMod 2)
  | [], f => f
  | a :: xs, f =>
    let u := restore xs f
    u + (1 - u a.2) • a.1

theorem triangular (L : List ((V →ₗ[ZMod 2] ZMod 2) × V))
    (h : L.Pairwise (fun a b => a.1 b.2 = 0))
    (g : ∀ a ∈ L, a.1 a.2 = 1)
    (f : V →ₗ[ZMod 2] ZMod 2) :
    (∀ a ∈ L, restore L f a.2 = 1) ∧
    ∀ v : V, (∀ a ∈ L, a.1 v = 0) → restore L f v = f v := by
  induction L with
  | nil => simp [restore]
  | cons a xs ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp g
    obtain ⟨even, keep⟩ := ih h.2 tail
    constructor
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hmem
      · simp [restore, head, add_sub_cancel]
      · simp [restore, h.1 b hmem, even b hmem]
    · intro v hv
      obtain ⟨ha, hs⟩ := List.forall_mem_cons.mp hv
      simp [restore, ha, keep v hs]

#print axioms triangular
end RestoringPossibleDifferences
