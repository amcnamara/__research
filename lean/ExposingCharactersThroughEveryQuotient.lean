import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith

namespace ExposingCharacters

open Real

/-- A realization has Y surviving characters. Each effective block removes
at least Y/2 of them and there are at least 2c log Y such blocks. -/
theorem meanLoss {ι : Type*} (s : Finset ι) (mass Y loss : ι → ℝ) (c : ℝ)
    (weights : ∀ i ∈ s, 0 ≤ mass i) (total : ∑ i ∈ s, mass i = 1)
    (live : ∀ i ∈ s, 1 ≤ Y i) (hc : 0 ≤ c)
    (localLoss : ∀ i ∈ s, c * (Y i * log (Y i)) ≤ loss i) :
    c * ((∑ i ∈ s, mass i * Y i) * log (∑ i ∈ s, mass i * Y i)) ≤
       ∑ i ∈ s, mass i * loss i := by
  have j := convexOn_mul_log.map_sum_le (p := Y) weights total
    (fun i hi => (zero_le_one.trans (live i hi) : Y i ∈ Set.Ici (0:ℝ)))
  simp only [smul_eq_mul] at j
  refine le_trans (mul_le_mul_of_nonneg_left j hc) ?_
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi => by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (localLoss i hi) (weights i hi)

/-- W is the expected number of characters after exposing each block
independently with probability 1-exp(-t). The loss is the expected
sum of the decreases from adjoining one further block, over all blocks. -/
theorem decay (W loss : ℝ → ℝ) (c t : ℝ) (ht : 0 ≤ t)
    (positive : ∀ x, 0 ≤ x → 0 < W x)
    (law : ∀ x, 0 ≤ x → HasDerivAt W (-loss x) x)
    (rate : ∀ x, 0 ≤ x → c * (W x * log (W x)) ≤ loss x) :
    log (W t) ≤ exp (-(c*t)) * log (W 0) := by
  let F := fun x => exp (c*x) * log (W x)
  have hF : ∀ x, 0 ≤ x → HasDerivAt F
      (c * exp (c*x) * log (W x) + exp (c*x) * (-loss x / W x)) x := by
    intro x hx
    have he := ((hasDerivAt_id' x).const_mul c).exp
    simp only [mul_one] at he
    simpa only [F,mul_comm (exp (c*x)) c] using
      he.mul ((law x hx).log (positive x hx).ne')
  have h : AntitoneOn F (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun x hx => (hF x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hF x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hxi
      have hx : 0 ≤ x := interior_subset hxi
      rw [(hF x hx).deriv]
      have a := (div_le_iff₀ (positive x hx)).mpr
        (show -loss x ≤ -(c*log (W x)) * W x by nlinarith only [rate x hx])
      nlinarith only [mul_le_mul_of_nonneg_left a (exp_pos (c*x)).le]
  have h0 := h (Set.left_mem_Ici (a:=0)) (show t ∈ Set.Ici 0 from ht) ht
  simp only [F,mul_zero,exp_zero,one_mul] at h0
  rw [exp_neg,inv_mul_eq_div]
  exact (le_div_iff₀ (exp_pos _)).mpr (by rw [mul_comm]; exact h0)

#print axioms meanLoss
#print axioms decay

end ExposingCharacters
