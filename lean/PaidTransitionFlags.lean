import Mathlib

/-! Every rejected training seed is charged. No positive minimum probability
for an individual direction is assumed. -/
namespace PaidTransitionFlags
open Finset

theorem retry (q : ℝ) (T : ℕ) (t0 : 0 < T) (hq : 0 ≤ q) (q1 : q ≤ 1) :
    q ≤ (q + 1/(T:ℝ)) * (1-(1-q)^T) := by
  have hp : 0 < (T : ℝ) := by exact_mod_cast t0
  have b := one_add_mul_le_pow (show -2 ≤ q by linarith) T
  have c := mul_le_mul_of_nonneg_left b (pow_nonneg (show 0 ≤ 1-q by linarith) T)
  have e : ((1-q)*(1+q))^T ≤ 1 := by
    apply pow_le_one₀
    · exact mul_nonneg (by linarith) (by linarith)
    · nlinarith
  rw [mul_pow] at e
  have h := c.trans e
  apply le_of_mul_le_mul_left _ hp
  have t : (T:ℝ) * (q + 1/(T:ℝ)) = (T:ℝ)*q + 1 := by field_simp; ring
  rw [← mul_assoc,t]
  linarith

/-- z is the real amplitude weighted by the square root of the training flag.
A zero flag therefore contributes zero on both sides. -/
theorem square {ι : Type} [Fintype ι] (T : ℕ) (t0 : 0 < T)
    (w q z a : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, 0 ≤ q i)
    (q1 : ∀ i, q i ≤ 1) (hz : ∀ i, (z i)^2 = q i * (a i)^2) :
    (∑ i, w i * z i)^2 ≤
    (∑ i, w i * (q i + 1/(T:ℝ))) *
      ∑ i, w i * ((1-(1-q i)^T) * (a i)^2) := by
  have hp : 0 < (T:ℝ) := by exact_mod_cast t0
  let d : ι → ℝ := fun i => q i + 1/(T:ℝ)
  have hd : ∀ i, 0 < d i := by
    intro i
    exact add_pos_of_nonneg_of_pos (hq i) (by positivity)
  have u : ∀ i, 0 ≤ w i * d i := fun i => mul_nonneg (hw i) (hd i).le
  have cs : (∑ i, w i * z i)^2 ≤
      (∑ i, w i * d i) * ∑ i, w i * ((z i)^2 / d i) := by
    refine sum_sq_le_sum_mul_sum_of_sq_eq_mul _ (fun i _ => u i)
      (fun i _ => mul_nonneg (hw i) (div_nonneg (sq_nonneg _) (hd i).le)) ?_
    intro i _
    have nz := (hd i).ne'
    field_simp
    ring
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun i _ => u i))
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  rw [div_le_iff₀ (hd i),hz i]
  have ht : q i ≤ d i * (1-(1-q i)^T) := retry (q i) T t0 (hq i) (q1 i)
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (a i))]

theorem numerator (base e x : ℝ) (he : 0 ≤ e)
    (room : 16*e ≤ base)
    (lower : base/4-e/4-e/2-e ≤ x) :
    base/8 ≤ x := by linarith

theorem success (f b k w x t : ℝ) (hf : 0 < f)
    (hb : k/2 ≤ b) (ht : 0 ≤ t)
    (second : x^2 ≤ w*t)
    (den : w ≤ 4*f)
    (num : f*b/128 ≤ x^2) :
    k/2048 ≤ (1/2)*t := by
  apply le_of_mul_le_mul_left _ hf
  linarith only [mul_le_mul_of_nonneg_left hb hf.le, second,
    mul_le_mul_of_nonneg_right den ht, num]

#print axioms retry
#print axioms square
#print axioms numerator
#print axioms success
end PaidTransitionFlags
