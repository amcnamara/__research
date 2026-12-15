import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CountFreeBucketSearch
open Finset

/-- The integral cap rounds up. There is no pre-query disturbance
at the first step. For L ≥ 2 the accumulated coefficient is ≤ 1/4. -/
theorem rounded (l r : ℝ) (hl : 2 ≤ l) (hr : 4*(l-1) ≤ r) :
    8*l*(l-1) ≤ r^2 := by
  have e := mul_self_le_mul_self (by linarith : 0 ≤ 4*(l-1)) hr
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ l-1)]

theorem absorb (c a d : ℝ) (h : c ≤ 2*a+2*d) (k : 4*d ≤ c) :
    c ≤ 4*a := by linarith

/-- r is the square root of the relaxed size. p is the prior
probability of force, d an upper bound for one address mass. -/
theorem firstCrossing (l r p d c v : ℝ)
    (hl : 0 < l) (hr : r ≤ 4*l) (hu : l ≤ r)
    (hd : 0 ≤ d) (hc : 0 ≤ c) (hp : p ≤ d*r^2)
    (hv : v ≤ 2*p*c/l + 8*l*d*c) : v ≤ 10*d*r*c := by
  have e : 2*r^2 + 8*l^2 ≤ 10*r*l := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hu)]
  refine hv.trans ?_
  rw [← le_sub_iff_add_le, div_le_iff₀ hl]
  have a := mul_le_mul_of_nonneg_right hp hc
  have b := mul_le_mul_of_nonneg_right e (mul_nonneg hd hc)
  linarith

/-- A monotone decrease in forcing weight among positive counts
cannot increase their posterior mean. Unnormalized weights are allowed. -/
theorem tilt {ι : Type*} (s : Finset ι) (w k f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i)
    (hop : ∀ i ∈ s, ∀ j ∈ s, (k i-k j)*(f i-f j) ≤ 0) :
    (∑ i ∈ s, w i*k i*f i)*(∑ i ∈ s, w i) ≤
    (∑ i ∈ s, w i*k i)*(∑ i ∈ s, w i*f i) := by
  have h :
      ∑ i ∈ s, ∑ j ∈ s, (w i*k i*f i*w j + w i*(w j*k j*f j)) ≤
      ∑ i ∈ s, ∑ j ∈ s, (w i*k i*(w j*f j) + w i*f i*(w j*k j)) := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    have e := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (hw i hi) (hw j hj)) (hop i hi j hj)
    linarith
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul] at h
  linarith

#print axioms rounded
#print axioms absorb
#print axioms firstCrossing
#print axioms tilt
end CountFreeBucketSearch
