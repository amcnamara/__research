import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A public prediction on a contiguous group in a hidden order.
P and F are earlier and later sites. The given identities on L hold
when the group contains no selected column or reverse row pivot.
-/

namespace CorrectingTheHiddenDiagonal

variable {I : Type*} (H L : I → I → ZMod 2) (P F : Finset I) (i : I)

/-- The coefficient test used by the reader, with only observed entries. -/
def fitsEarlier (a : I → ZMod 2) : Prop :=
  ∀ p ∈ P, H i p = ∑ j ∈ F, a j * H j p

theorem predict (x : ZMod 2)
    (diag : H i i = x + L i i)
    (ip : ∀ p ∈ P, H i p = L i p)
    (fi : ∀ j ∈ F, H j i = L j i)
    (fp : ∀ j ∈ F, ∀ p ∈ P, H j p = L j p)
    (row : ∃ r : I → ZMod 2, ∀ p, L i p = ∑ j ∈ F, r j * L j p)
    (col : ∃ c : I → ZMod 2, ∀ j, L j i = ∑ p ∈ P, L j p * c p) :
    (∃ a, fitsEarlier H P F i a) ∧
    ∀ a, fitsEarlier H P F i a → H i i - ∑ j ∈ F, a j * H j i = x := by
  obtain ⟨r, hr⟩ := row
  obtain ⟨c, hc⟩ := col
  constructor
  · refine ⟨r, ?_⟩
    intro p hp
    rw [ip p hp, hr p]
    exact Finset.sum_congr rfl (fun j hj => by rw [fp j hj p hp])
  intro a ha
  have entry (p) (hp : p ∈ P) : L i p = ∑ j ∈ F, a j * L j p := by
    rw [← ip p hp, ha p hp]
    exact Finset.sum_congr rfl (fun j hj => by rw [fp j hj p hp])
  have calcEntry : (∑ j ∈ F, a j * H j i) = L i i := by
    calc
      _ = ∑ j ∈ F, ∑ p ∈ P, a j * L j p * c p := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [fi j hj, hc j, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun p _ => mul_assoc _ _ _ |>.symm)
      _ = ∑ p ∈ P, L i p * c p := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun p hp => by rw [entry p hp, Finset.sum_mul])
      _ = L i i := (hc i).symm
  rw [diag, calcEntry, add_sub_cancel_right]

#print axioms predict

end CorrectingTheHiddenDiagonal
