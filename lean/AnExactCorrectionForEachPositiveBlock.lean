import Mathlib.Tactic

/-! Project a coordinate onto a shared kernel. Its loss is estimable
without a lower bound on the singular values of the equations. -/
noncomputable section
namespace AnExactCorrectionForEachPositiveBlock
open Finset

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
  (A : J → I → ℝ)
  (orth : ∀ j k, ∑ t, A j t * A k t = if j = k then 1 else 0)

def removed (i t : I) := ∑ j, A j i * A j t

def test (i : I) (f : I → ℝ) := f i - ∑ t, removed A i t * f t

include orth in
theorem component (i : I) (k : J) :
    ∑ t, removed A i t * A k t = A k i := by
  simp only [removed, sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,orth]
  simp

include orth in
theorem exactZero (i : I) (w : J → ℝ) :
    test A i (fun t => ∑ j, w j * A j t) = 0 := by
  simp only [test,mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ j t, removed A i t * (w j * A j t) =
    w j * (removed A i t * A j t) by intros; ring, ← mul_sum, component A orth]
  simp

include orth in
theorem small (bad : Finset I) (d : ℝ)
    (h : ∀ i ∈ bad, d ≤ ∑ t, (removed A i t)^2) :
    bad.card * d ≤ (Fintype.card J : ℝ) := by
  have row (i : I) : ∑ t, (removed A i t)^2 = ∑ j, (A j i)^2 := by
    simp_rw [sq]
    conv_lhs =>
      arg 2; ext t; arg 2; rw [removed]
    simp only [mul_sum]
    rw [sum_comm]
    simp_rw [show ∀ j t, removed A i t * (A j i * A j t) =
      A j i * (removed A i t * A j t) by intros; ring, ← mul_sum, component A orth]
  calc
    _ = ∑ _i ∈ bad, d := by simp
    _ ≤ ∑ i ∈ bad, ∑ t, (removed A i t)^2 := sum_le_sum h
    _ ≤ ∑ i, ∑ t, (removed A i t)^2 :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; positivity)
    _ = _ := by
      simp_rw [row]
      rw [sum_comm]
      simp [sq,orth]

omit [DecidableEq J] in
theorem preserves (i : I) (f : I → ℝ) (d M : ℝ)
    (cost : ∑ t, (removed A i t)^2 ≤ d)
    (size : ∑ t, (f t)^2 ≤ M)
    (pos : 0 < f i) (margin : d*M < (f i)^2) :
    0 < test A i f := by
  have q := sum_mul_sq_le_sq_mul_sq univ (removed A i) f
  have l := q.trans (mul_le_mul cost size (by positivity)
    (le_trans (by positivity) cost))
  have u := sq_lt_sq.mp (lt_of_le_of_lt l margin)
  rw [abs_of_pos pos] at u
  exact sub_pos.mpr ((le_abs_self _).trans_lt u)

#print axioms small
#print axioms exactZero
#print axioms preserves
end AnExactCorrectionForEachPositiveBlock
