import AveragingTheActiveEdgeSigns

/-! Record an ordinary local probability and an upper bound on the
weighted certificate value. The weights on full words can have either sign. -/

namespace PriceOnTheGenuineAddressTable
open Finset
variable {I B Y J : Type} [Fintype I] [Fintype B] [Fintype Y] [Fintype J]

/-- On a fixed tap outcome, the nonzero signed Fourier terms act by
permutation on the whole list, including zeros. -/
theorem tap (a : I → ℝ)
    (act : ∀ i, a i ≠ 0 → ∃ e : Equiv.Perm I, ∀ j, a (e j) = a i * a j) :
    0 ≤ ∑ i, a i := by
  by_cases h : ∀ i, 0 ≤ a i
  · exact sum_nonneg (fun i _ => h i)
  push_neg at h
  obtain ⟨i, hi⟩ := h
  obtain ⟨e, he⟩ := act i hi.ne
  have eq := Equiv.sum_comp e a
  simp_rw [he, ← mul_sum] at eq
  have z : a i - 1 ≠ 0 := by linarith
  have p : (a i - 1) * ∑ j, a j = 0 := by linarith
  exact le_of_eq ((mul_eq_zero.mp p).resolve_left z).symm

/-- The density bound is multiplied by the squared norm of the
coefficient vector, with no factor for the number of placements. -/
theorem cost [DecidableEq I] (sgn : Y → I → ℝ)
    (orth : ∀ i j, ∑ y, sgn y i * sgn y j =
      if i = j then (Fintype.card Y : ℝ) else 0)
    (a : I → ℝ) (coef : ∑ i, (a i)^2 ≤ 1)
    (weight f : Y → ℝ) (C : ℝ)
    (small : ∀ y, (weight y)^2 ≤ C^2 * (∑ i, sgn y i * a i)^2) :
    (∑ y, weight y * f y)^2 ≤
      (C^2 * Fintype.card Y) * (∑ y, (f y)^2) := by
  have energy := AveragingTheActiveEdgeSigns.diagonal sgn orth (fun i (_ : Unit) => a i)
  simp at energy
  refine (sum_mul_sq_le_sq_mul_sq univ weight f).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (sum_le_sum (fun y _ => small y)).trans ?_
  rw [← mul_sum, energy]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) coef) (by positivity)

theorem charge (w f u : Y → ℝ) (β : ℝ) (v g : J → Y → ℝ)
    (unitMass : ∑ y, w y = 1) (cone : 0 ≤ ∑ y, w y * u y)
    (kernel : ∀ j, ∑ y, w y * (v j y * g j y) = 0)
    (identity : ∀ y, f y - β = u y + ∑ j, v j y * g j y) :
    β ≤ ∑ y, w y * f y := by
  have z : ∑ y, w y * (f y - β) = ∑ y, w y * u y := by
    simp_rw [identity, mul_add, mul_sum]
    rw [sum_add_distrib, sum_comm]
    simp [kernel]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, unitMass] at z
  linarith

#print axioms tap
#print axioms cost
#print axioms charge
end PriceOnTheGenuineAddressTable
