import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ShiftedDiagonalMoments

open Finset

variable {I : Type*} [LinearOrder I]

def upper (b : I → ℝ) (i j : I) :=
  if i = j then b i ^ 2 else if i < j then 2*b i*b j else 0

theorem both (b : I → ℝ) (i j : I) :
    upper b i j + upper b j i = 2*b i*b j := by
  rcases lt_trichotomy i j with h | h | h
  · simp [upper, h.ne, Ne.symm h.ne, h, not_lt.mpr h.le]
  · subst j; simp [upper]; ring
  · simp [upper, h.ne, Ne.symm h.ne, h, not_lt.mpr h.le]; ring

theorem upper_square (s : Finset I) (b : I → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, upper b i j) = (∑ i ∈ s, b i)^2 := by
  have twice : (∑ i ∈ s, ∑ j ∈ s, upper b i j) + (∑ i ∈ s, ∑ j ∈ s, upper b j i)
      = 2 * (∑ i ∈ s, b i)^2 := by
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib, both]
    rw [sq, sum_mul, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_sum,mul_assoc]
  rw [sum_comm (s := s) (t := s) (f := fun i j => upper b j i)] at twice
  linarith only [twice]

def tail (s : Finset I) (b : I → ℝ) (i : I) := ∑ j ∈ s with i ≤ j, b j
def headMass (s : Finset I) (w : I → ℝ) (i : I) := ∑ j ∈ s with j ≤ i, w j

theorem duality (s : Finset I) (w b : I → ℝ) :
    (∑ i ∈ s, headMass s w i * b i) = ∑ j ∈ s, w j * tail s b j := by
  simp only [headMass, tail, sum_mul, mul_sum, sum_filter]
  rw [sum_comm]
  simp only [ite_mul,mul_ite,zero_mul,mul_zero]

theorem shifted (s : Finset I) (w b : I → ℝ) :
    (∑ i ∈ s, headMass s w i * (b i * (b i + 2 * ∑ j ∈ s with i < j, b j)))
      = ∑ i ∈ s, w i * (tail s b i)^2 := by
  rw [duality]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  unfold tail
  rw [← upper_square]
  refine sum_congr rfl fun i hi => ?_
  have hrow (j : I) :
      upper b i j = (if j = i then b i^2 else 0) + (if i < j then 2*b i*b j else 0) := by
    by_cases h : j = i
    · subst j; simp [upper]
    · simp [upper,h,Ne.symm h]
  have sub : (s.filter (k ≤ ·)).filter (i < ·) = s.filter (i < ·) := by
    ext j
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1, (mem_filter.mp hi).2.trans h.2.le⟩,h.2⟩⟩
  rw [sum_congr rfl (fun j _ => hrow j),sum_add_distrib, sum_ite_eq', if_pos hi,
      ← sum_filter,sub,← mul_sum]
  ring

omit [LinearOrder I] in
theorem product_bound (s : Finset I) (w z f : I → ℝ) (L : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (le : ∀ i ∈ s, z i ≤ L * w i) :
    (∑ i ∈ s, w i * f i) * (∑ j ∈ s, z j * f j)
      ≤ L * (∑ i ∈ s, w i) * ∑ i ∈ s, w i * (f i)^2 := by
  have bound (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      2 * (w i * f i * (z j * f j)) ≤
        L * (w i * f i^2 * w j + w i * (w j * f j^2)) := by
    have a := mul_nonneg (mul_nonneg (hw i hi) (hz j hj)) (sq_nonneg (f i - f j))
    have b := mul_le_mul_of_nonneg_right (le j hj)
      (mul_nonneg (hw i hi) (add_nonneg (sq_nonneg (f i)) (sq_nonneg (f j))))
    linarith only [a,b]
  have both := sum_le_sum (s := s) fun i hi =>
    sum_le_sum (s := s) fun j hj => bound i hi j hj
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at both
  linarith only [both]

/-- The two head masses for the weight-zero evaluation and its shift by
one. In the application w_i is C_i − C_{i−1}, z_i is C_i + C_{i−1}. -/
theorem shifted_bound (s : Finset I) (w z b : I → ℝ) (L : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hz : ∀ i ∈ s, 0 ≤ z i)
    (le : ∀ i ∈ s, z i ≤ L * w i) :
    (∑ i ∈ s, headMass s w i * b i) * (∑ i ∈ s, headMass s z i * b i)
      ≤ L * (∑ i ∈ s, w i) *
        ∑ i ∈ s, headMass s w i * (b i * (b i + 2 * ∑ j ∈ s with i < j, b j)) := by
  rw [duality,duality,shifted]
  exact product_bound s w z (tail s b) L hw hz le

end ShiftedDiagonalMoments

#print axioms ShiftedDiagonalMoments.shifted
#print axioms ShiftedDiagonalMoments.shifted_bound
