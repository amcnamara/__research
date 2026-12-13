import Mathlib.Tactic

namespace FirstDiscountedPrismFlag
open Real

/-- Normalize the low and high endpoints by L and U. Either the inherited
    power bound holds, or the child has been cut at a discount. The first
    branch is the tangent argument of EightLayerPrismWeights. -/
theorem child_or_stop (t r x y a b : ℝ)
    (h : y ≤ x ^ r ∨ (1 + a * (y - 1)) ^ t ≤ 1 - b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1)
    (link : t * a * r = b) :
    (1 + a * (y - 1)) ^ t ≤ 1 + b * (x - 1) := by
  rcases h with h | h
  · have s : -1 ≤ a * (y - 1) := by nlinarith [mul_nonneg ha hy]
    have u := rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith) hr hr'
    rw [show (1:ℝ) + (x-1) = x by ring] at u
    refine (rpow_one_add_le_one_add_mul_self s ht ht').trans ?_
    rw [← link]
    linarith only [mul_le_mul_of_nonneg_left (h.trans u) (mul_nonneg ht ha)]
  · have hb : 0 ≤ b := by rw [← link]; positivity
    linarith only [h, mul_nonneg hb hx]

/-- A cap on the unnormalized upper end suffices independently of the
    lower end and of the number of children beyond the cut. -/
theorem stop (U L u cap t : ℝ) (hU : 0 < U) (hL : 0 ≤ L)
    (hu : 0 ≤ u) (hc : u ≤ cap) (ht : 0 ≤ t)
    (budget : ((1+cap)/(1+U))^t ≤ 1/(1+L)) :
    (1 + U/(1+U)*(u/U-1))^t ≤ 1-L/(1+L) := by
  rw [show 1 + U/(1+U)*(u/U-1) = (1+u)/(1+U) by field_simp; ring,
      show 1-L/(1+L) = 1/(1+L) by field_simp]
  refine le_trans ?_ budget
  exact Real.rpow_le_rpow (by positivity) (by gcongr) ht

/-- A=normalized high denominators, B=normalized low denominators.
    At the parent the normalized odds are the reciprocal products. -/
theorem parent (A B : Fin 5 → ℝ) (t : ℝ) (p : ∀ i, 0 < A i)
    (q : ∀ i, 0 < B i) (h : ∀ i, A i ^ t ≤ B i) :
    (∏ i, B i)⁻¹ ≤ ((∏ i, A i)⁻¹)^t := by
  have a : 0 < ∏ i, A i := Finset.prod_pos fun i _ => p i
  have b : 0 < ∏ i, B i := Finset.prod_pos fun i _ => q i
  rw [Real.inv_rpow a.le,inv_le_inv₀ b (Real.rpow_pos_of_pos a _),
    ← Real.finset_prod_rpow Finset.univ A (fun i _ => (p i).le) t]
  exact Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (p i).le _) (fun i _ => h i)

/-- For independent tail contacts on the explicit growing test, the
    old local midpoint differs from the exact probability by over .255.
    The same inequality uses only the exterior count, even with edges. -/
theorem missed (z : ℝ) (hz : 11 ≤ z) :
    255/1000 < (32*z+1)/(34*z+3) - (13/31+16/17)/2 := by
  have hp : 0 < 34*z+3 := by linarith
  rw [lt_sub_iff_add_lt,lt_div_iff₀ hp]
  linarith

#print axioms child_or_stop
#print axioms stop
#print axioms parent
#print axioms missed

end FirstDiscountedPrismFlag
