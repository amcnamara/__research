import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! A path is held fixed. Under the comparison law the two inputs are
independent of it and of one another. The two prefix densities attaining
large values on the path need not reach their maxima at the same time. -/
namespace SignedConversation

open Finset Real
variable {X Y I J : Type*} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

theorem cross (p : X → ℝ) (q : Y → ℝ)
    (f : I → X → ℝ) (g : J → Y → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hf : ∀ i x, 0 ≤ f i x) (hg : ∀ j y, 0 ≤ g j y)
    (mf : ∀ i, ∑ x, p x * f i x = 1)
    (mg : ∀ j, ∑ y, q y * g j y = 1)
    (R : ℝ) (hit : X → Y → Prop) [∀ x y, Decidable (hit x y)]
    (lift : ∀ x y, hit x y → ∃ i j, R ≤ f i x * g j y) :
    ∑ x, p x * ∑ y, q y * (if hit x y then R else 0)
        ≤ (Fintype.card I : ℝ) * Fintype.card J := by
  have point (x : X) (y : Y) :
      (if hit x y then R else 0) ≤ (∑ i, f i x) * ∑ j, g j y := by
    have nf : 0 ≤ ∑ i, f i x := sum_nonneg fun i _ => hf i x
    have ng : 0 ≤ ∑ j, g j y := sum_nonneg fun j _ => hg j y
    split
    · next h =>
        obtain ⟨i,j,hij⟩ := lift x y h
        exact hij.trans (mul_le_mul
          (single_le_sum (s := univ) (fun l _ => hf l x) (mem_univ i))
          (single_le_sum (s := univ) (fun l _ => hg l y) (mem_univ j))
          (hg j y) nf)
    · exact mul_nonneg nf ng
  have left : ∑ x, p x * ∑ i, f i x = (Fintype.card I : ℝ) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp [mf]
  have right : ∑ y, q y * ∑ j, g j y = (Fintype.card J : ℝ) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    simp [mg]
  rw [← left, ← right, sum_mul]
  apply sum_le_sum
  intro x _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hp x)
  rw [mul_sum]
  apply sum_le_sum
  intro y _
  rw [mul_left_comm _ (q y)]
  exact mul_le_mul_of_nonneg_left (point x y) (hq y)

/-- Relative entropy with an additive price on the comparison mass.
The pointwise inequality is the tangent used in SpectralAdviceTilt. -/
theorem charge (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (mp : ∑ i, p i = 1) (mq : ∑ i, q i = 1)
    (H : I → Prop) [DecidablePred H] (w : ℝ) :
    w * ∑ i, (if H i then p i else 0)
       ≤ ∑ i, p i * log (p i / q i) +
         (exp w - 1) * ∑ i, (if H i then q i else 0) := by
  have point (i : I) :
      w * (if H i then p i else 0) ≤ p i * log (p i / q i)
        + (exp w - 1) * (if H i then q i else 0) + (q i - p i) := by
    have aux (z : ℝ) :
        p i * z ≤ p i * log (p i / q i) + q i * exp z - p i := by
      rcases (hp i).eq_or_lt with h|h
      · simpa [← h] using (mul_pos (hq i) (exp_pos z)).le
      have e := mul_le_mul_of_nonneg_left
        (log_le_sub_one_of_pos (div_pos (mul_pos (hq i) (exp_pos z)) h)) h.le
      rw [log_div (mul_pos (hq i) (exp_pos z)).ne' h.ne',
          log_mul (hq i).ne' (exp_pos _).ne', log_exp,
          mul_sub, mul_sub, mul_div_cancel₀ _ h.ne', mul_one] at e
      rw [log_div h.ne' (hq i).ne']
      linarith
    by_cases h : H i
    · simp only [if_pos h]
      linarith only [aux w]
    · simp only [if_neg h]
      have t := aux 0
      rw [exp_zero] at t
      linarith only [t]
  have h := sum_le_sum (s := univ) fun i _ => point i
  rwa [sum_add_distrib, sum_add_distrib, sum_sub_distrib, mp, mq,
       sub_self, add_zero, ← mul_sum, ← mul_sum] at h

#print axioms cross
#print axioms charge
end SignedConversation
