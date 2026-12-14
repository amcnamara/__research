import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace SharedMemoryEffect

theorem pair_bound (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : t ^ 2 ≤ a * b) : |2 * t / (a + b)| ≤ 1 := by
  have h1 : 0 ≤ a + b := add_nonneg ha hb
  rcases h1.eq_or_lt with hz | hp
  · simp [← hz]
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
  have h2 : (2*t)^2 ≤ (a+b)^2 := by nlinarith [sq_nonneg (a-b)]
  rw [abs_le]
  constructor
  · by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left hh hp]
  · by_contra! hh
    nlinarith [mul_lt_mul_of_pos_left hh hp]

private theorem numerator (a b t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : t ^ 2 ≤ a * b) :
    a * (2 * t / (a + b)) + b * (2 * t / (b + a)) = 2*t := by
  rcases (add_nonneg ha hb).eq_or_lt with hz | hp
  · have : a = 0 := by linarith
    subst a
    simp only [zero_mul] at h
    have : t = 0 := by nlinarith
    simp [this]
  rw [add_comm b, ← add_mul]
  field_simp

/-- Old input density times opposite diagonal is the proposal q.
    The real part of the mixed term t may have either sign. -/
theorem weighted_effect_swap {X : Type} [Fintype X] (q t : X → X → ℝ)
    (nonneg : ∀ i j, 0 ≤ q i j) (symm : ∀ i j, t i j = t j i)
    (bound : ∀ i j, t i j ^ 2 ≤ q i j * q j i) :
    (∑ i, ∑ j, q i j * (2 * t i j / (q i j + q j i))) = ∑ i, ∑ j, t i j := by
  let f (i j : X) := q i j * (2 * t i j / (q i j + q j i))
  have eq : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := Finset.sum_comm
  have aux (i j : X) : f i j + f j i = 2 * t i j := by
    unfold f
    rw [symm j i]
    exact numerator _ _ _ (nonneg i j) (nonneg j i) (bound i j)
  have h := Finset.sum_congr (rfl : (Finset.univ : Finset X) = _) fun i _ =>
    Finset.sum_congr (rfl : (Finset.univ : Finset X) = _) fun j _ => aux i j
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h
  rw [eq] at h
  unfold f at h
  linarith

/-- The common denominator bounds the second moment by a linear
    combination of the row and column masses of the squared effect. -/
theorem moment_charge (x y b t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b) (ht : t^2 ≤ x*y*b) :
    2*t^2 / (x+y) ≤ (x+y)*b/2 := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · simp [← h]
  rw [div_le_iff₀ h]
  nlinarith [mul_nonneg (sq_nonneg (x-y)) hb]

#print axioms pair_bound
#print axioms weighted_effect_swap
#print axioms moment_charge
end SharedMemoryEffect
