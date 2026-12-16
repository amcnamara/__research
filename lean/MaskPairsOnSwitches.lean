import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pairing the Fourier labels of the first power-sum block at the
public mask. The weights need only obey a product constraint. -/
namespace MaskPairsOnSwitches

open Finset
variable {I : Type*} [Fintype I]

theorem tiltedPair (w v x y : ℝ) (hw : 0 < w) (h : 1 ≤ w*v) :
    2*x*y ≤ w*(x*x) + v*(y*y) := by
  apply le_of_mul_le_mul_left _ hw
  nlinarith [sq_nonneg (w*x-y), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)]

theorem paired (shift : Equiv.Perm I) (amp weight : I → ℝ)
    (pos : ∀ i, 0 < weight i)
    (test : ∀ i, 1 ≤ weight i * weight (shift i)) :
    ∑ i, amp i * amp (shift i) ≤ ∑ i, weight i * (amp i * amp i) := by
  have h := sum_le_sum (s := univ) fun i _ =>
    tiltedPair _ _ (amp i) (amp (shift i)) (pos i) (test i)
  rw [sum_add_distrib, Equiv.sum_comp shift
    (fun i => weight i * (amp i * amp i))] at h
  simp_rw [mul_assoc] at h
  rw [← mul_sum] at h
  linarith

/-- A sign-only experiment. The overlap matrix may contain all
environment registers, with no clean-output assumption. Only the surviving
entries need to be bounded by the products of the branch norms. -/
theorem score {S : Type*} [Fintype S] [DecidableEq I] (shift : Equiv.Perm I)
    (amp weight : I → ℝ) (phase : S → I → ℝ)
    (mask : S → ℝ) (overlap : I → I → ℝ)
    (orth : ∀ i j, ∑ s, mask s * (phase s i * phase s j) =
      if j = shift i then 1 else 0)
    (bound : ∀ i, overlap i (shift i) ≤ amp i * amp (shift i))
    (pos : ∀ i, 0 < weight i)
    (test : ∀ i, 1 ≤ weight i * weight (shift i)) :
    ∑ s, mask s * (∑ i, ∑ j, phase s i * phase s j * overlap i j) ≤
    ∑ i, weight i * (amp i * amp i) := by
  apply le_trans _ (paired shift amp weight pos test)
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_assoc (mask _) (_ * _), ← sum_mul, orth]
  simpa using bound i

/-- A tensor tilt also works on correlated amplitudes. -/
theorem tensor {J : Type*} [Fintype J] (shift : Equiv.Perm I)
    (amp : I → ℝ) (w : J → I → ℝ)
    (pos : ∀ j i, 0 < w j i)
    (test : ∀ j i, 1 ≤ w j i * w j (shift i)) :
    ∑ i, amp i * amp (shift i) ≤ ∑ i, (∏ j, w j i) * (amp i * amp i) := by
  apply paired shift amp
  · exact fun i => prod_pos fun j _ => pos j i
  · intro i
    rw [← prod_mul_distrib]
    have b : (∏ _j : J, (1 : ℝ)) ≤ ∏ j, w j i * w j (shift i) :=
      prod_le_prod (fun _ _ => zero_le_one) (fun j _ => test j i)
    simpa using b

#print axioms MaskPairsOnSwitches.score
#print axioms MaskPairsOnSwitches.tensor
#print axioms MaskPairsOnSwitches.tiltedPair
#print axioms MaskPairsOnSwitches.paired

end MaskPairsOnSwitches
