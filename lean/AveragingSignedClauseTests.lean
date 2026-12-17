import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pass from estimates on lists (allowing repeated entries) to one estimate
on a dense coefficient vector. Take the entry signs into A, which in
the application is a symmetric moment table of diagonal one.
-/
namespace AveragingSignedClauseTests

open Finset

variable {I : Type*} [Fintype I]

noncomputable def row (A : I → I → ℝ) : List I → I → ℝ
  | [], _ => 0
  | j :: xs, i => A i j + row A xs i

noncomputable def cross (A : I → I → ℝ) : List I → ℝ
  | [] => 0
  | j :: xs => cross A xs + 2 * row A xs j

/-- Bound the full quadratic average from one common list bound. -/
theorem dense (A : I → I → ℝ) (p : I → ℝ)
    (pos : ∀ i, 0 ≤ p i) (norm : ∑ i, p i = 1)
    (k : ℕ) (B : ℝ)
    (lb : ∀ xs : List I, xs.length = k → B ≤ k + cross A xs) :
    B ≤ (k : ℝ) + (k : ℝ) * ((k : ℝ) - 1) *
      ∑ i, p i * ∑ j, p j * A j i := by
  let m (i : I) := ∑ j, p j * A j i
  let mu := ∑ i, p i * m i
  let avg (xs : List I) := ∑ i, p i * row A xs i
  have av (xs : List I) (i : I) : avg (i :: xs) = m i + avg xs := by
    simp [avg, row, m, mul_add, sum_add_distrib]
  have aux : ∀ (t : ℕ) (xs : List I), xs.length + t = k →
      B ≤ (k : ℝ) + cross A xs + 2 * t * avg xs +
        (t : ℝ) * ((t : ℝ) - 1) * mu := by
    intro t
    induction t with
    | zero =>
      intro xs eq
      simpa using lb xs (by simpa using eq)
    | succ t ih =>
      intro xs eq
      let c := (k : ℝ) + cross A xs + 2 * t * avg xs + (t : ℝ) * (t - 1 : ℝ) * mu
      have one (i : I) :
          p i * B ≤ p i * c + 2 * (p i * row A xs i) +
                               (2 * t : ℝ) * (p i * m i) := by
        have h := mul_le_mul_of_nonneg_left (ih (i :: xs) (by
          simp only [List.length_cons, Nat.add_assoc, Nat.add_comm 1]
          exact eq)) (pos i)
        rw [cross, av] at h
        exact h.trans_eq (by unfold c; ring)
      have h := sum_le_sum (fun i (_ : i ∈ univ) => one i)
      rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, norm, one_mul,
        one_mul, ← mul_sum, ← mul_sum] at h
      change B ≤ c + 2 * avg xs + (2 * t : ℝ) * mu at h
      push_cast
      exact h.trans_eq (by unfold c; ring)
  simpa [cross, avg, row, mu, m] using aux k [] (by simp)

end AveragingSignedClauseTests

#print axioms AveragingSignedClauseTests.dense
