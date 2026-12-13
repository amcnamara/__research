import Mathlib.Tactic

/- An inactive choice can attenuate any internal flag. The child tangent
   is written in normalized odds x=l/L and y=u/U with a=U/(1+U). -/
namespace EightLayerPrismWeights

theorem child_tangent (x y a b θ ρ : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ θ) (ht' : θ ≤ 1)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1) (link : θ * a * ρ = b)
    (h : y ≤ x ^ ρ) :
    (1 + a * (y - 1)) ^ θ ≤ 1 + b * (x - 1) := by
  have s : -1 ≤ a * (y - 1) := by nlinarith [mul_nonneg ha hy]
  have t := rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith) hr hr'
  rw [show (1:ℝ) + (x - 1) = x by ring] at t
  refine (rpow_one_add_le_one_add_mul_self s ht ht').trans ?_
  rw [← link]
  linarith only [mul_le_mul_of_nonneg_left (h.trans t) (mul_nonneg ht ha)]

/-- A desired slope K has a valid exponent if these two products bracket it.
    Here the hypotheses are also the two scaled ratio bounds. -/
theorem endpoint (l u L U K : ℝ) (hL : 0 < L)
    (first : u * L ≤ l * U) (second : (1+u)*(1+L) ≤ (1+l)*(1+U))
    (k₁ : 1+U ≤ K*(1+L)) (k₂ : K * L ≤ U) :
    u - U ≤ K * (l - L) := by
  rcases le_total l L with h|h
  · apply le_of_mul_le_mul_left _ hL
    linarith only [first, mul_le_mul_of_nonpos_right k₂ (sub_nonpos.mpr h)]
  · apply le_of_mul_le_mul_left _ (show 0 < 1+L by linarith)
    linarith only [second, mul_le_mul_of_nonneg_right k₁ (sub_nonneg.mpr h)]

theorem upper_slope (L U s : ℝ) (h : L ≤ U) (h₁ : s^2*L*U ≤ 1) :
    (1+s*U)^2*L ≤ (1+s*L)^2*U := by
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h₁)]

theorem lower_slope (L U s : ℝ) (hl : 0 < L) (h : L ≤ U) (hs : 1 ≤ s) :
    (1+U)*(1+s*L)^2 ≤ (1+L)*(1+s*U)^2 := by
  have h₀ := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hs)
  have hs₀ : 0 < s := by linarith
  have h₁ : 0 ≤ 1+s*L := by positivity
  have hu : 0 < U := hl.trans_le h
  have h₂ : 1+s*L ≤ 1+s*U := by gcongr
  calc
    _ ≤ (1+L)*(1+s*U)*(1+s*L) := by
      linarith only [mul_le_mul_of_nonneg_right
        (show (1+U)*(1+s*L) ≤ (1+L)*(1+s*U) by linarith only [h₀]) h₁]
    _ ≤ (1+L)*(1+s*U)^2 := by rw [sq, ← mul_assoc]; gcongr

/-- A=1+sL, B=1+sU, a=1+sum(low), c=1+sum(high).
    Adding the two endpoint lines gives h. -/
theorem width (A B a c : ℝ) (p : 0 < A) (q : A ≤ B)
    (pa : 0 < a) (pc : 0 < c)
    (h : A^2 * (c-B) ≤ B^2 * (a-A)) :
    1/a - 1/c ≤ 1/A - 1/B := by
  have pb : 0 < B := p.trans_le q
  have w : 0 ≤ B^2*((B-A)*a*c-A*B*(c-a)) := by
    rw [show B^2*((B-A)*a*c-A*B*(c-a)) =
          (B-A)*A^2*(c-B)^2 + ((B-A)*c + A*B)*(B^2*(a-A)-A^2*(c-B)) by ring]
    have : 0 ≤ B-A := sub_nonneg.mpr q
    exact add_nonneg (by positivity)
      (mul_nonneg (by positivity) (sub_nonneg.mpr h))
  have g := nonneg_of_mul_nonneg_right w (sq_pos_of_pos pb)
  field_simp
  rw [div_le_div_iff₀ (mul_pos pa pc) (mul_pos p pb)]
  linarith only [g]

#print axioms child_tangent
#print axioms endpoint
#print axioms upper_slope
#print axioms lower_slope
#print axioms width

end EightLayerPrismWeights
