import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace ForcedBucketPrices
open Finset

/-- p and q are masses of the two monochromatic events.
The per-site comparison follows from the binomial coefficient identity. -/
theorem colors (p q a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p*b ≤ q*a) :
    (p/a + q/b)*(a+b) ≤ 4*(p+q) := by
  have hb := ha.trans_le hab
  have e := (div_le_div_iff₀ ha hb).mpr h
  calc
    _ ≤ (q/b + q/b)*(b+b) :=
      mul_le_mul (add_le_add e le_rfl) (add_le_add hab le_rfl)
        (add_nonneg ha.le hb.le)
        (add_nonneg (div_nonneg hq hb.le) (div_nonneg hq hb.le))
    _ = 4*((q/b)*b) := by ring
    _ ≤ _ := by rw [div_mul_cancel₀ _ hb.ne']; linarith

/-- Bound the forced fraction on the high density event. -/
theorem tail (p k t : ℝ) (hp : 0 ≤ p) (h : p*k ≤ 1)
    (ht : 0 ≤ t) (hk : t ≤ k) : p*t^2 ≤ k := by
  calc
    p*t^2 ≤ p*(k*k) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (mul_self_le_mul_self ht hk) hp
    _ = p*k*k := by ring
    _ ≤ 1*k := mul_le_mul_of_nonneg_right h (ht.trans hk)
    _ = k := one_mul _

/-- Charge unconditional expected work on the low-density part of
the conditional law. High-density mass is paid once. -/
theorem split {ι : Type*} (s : Finset ι) (p v c u : ι → ℝ) (d : ℝ)
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hv : ∀ i ∈ s, v i ≤ d*c i + u i) :
    (∑ i ∈ s, p i*v i) ≤
    d*(∑ i ∈ s, p i*c i) + ∑ i ∈ s, p i*u i := by
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  exact (mul_le_mul_of_nonneg_left (hv i hi) (hp i hi)).trans_eq (by ring)

-- Pair the conditioned and unconditioned active query probabilities
-- over histories, step indices, and the two oracle distributions.
theorem joint {ι : Type*} (s : Finset ι) (w f u d : ι → ℝ) (a : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, 0 ≤ f i)
    (hu : ∀ i ∈ s, 0 ≤ u i) (ha : 0 ≤ a)
    (hd : ∀ i ∈ s, d i ^ 2 = a*f i*u i) :
    (∑ i ∈ s, w i*d i)^2 ≤
      a*(∑ i ∈ s, w i*f i)*(∑ i ∈ s, w i*u i) := by
  rw [mul_sum s _ a]
  refine sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => w i*d i)
    (f := fun i => a*(w i*f i))
    (g := fun i => w i*u i)
    (fun i hi => mul_nonneg ha (mul_nonneg (hw i hi) (hf i hi)))
    (fun i hi => mul_nonneg (hw i hi) (hu i hi)) ?_
  intro i hi
  rw [mul_pow, hd i hi]
  ring

#print axioms joint
#print axioms colors
#print axioms tail
#print axioms split
end ForcedBucketPrices
