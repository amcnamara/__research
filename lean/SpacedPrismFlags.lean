import Mathlib.Tactic

namespace SpacedPrismFlags

/-- The final tangent uses a common slope but may choose separate exponents. -/
theorem intercept (l u x y r k : ℝ) (hl : 0 ≤ l) (hx : 0 < x) (hy : 0 < y)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (link : k^2*x = r*y)
    (power : u/y ≤ (l/x)^r) : u ≤ k^2*l+(1-r)*y := by
  have t := rpow_one_add_le_one_add_mul_self (s := l/x-1)
    (by linarith [div_nonneg hl hx.le]) hr hr'
  rw [show (1:ℝ) + (l/x-1) = l/x by ring] at t
  have b := (div_le_iff₀ hy).mp (power.trans t)
  refine b.trans ?_
  apply le_of_mul_le_mul_right _ hx
  field_simp
  linarith only [congrArg (fun z => z*l) link]

/-- Denominators a and c use the two lower, respectively upper, odds. -/
theorem spaced_width (a c k H : ℝ) (pa : 0 < a) (ac : a ≤ c)
    (ph : 0 < H) (h : c ≤ k^2*a-H) :
    1/a - 1/c ≤ (k-1)^2/H := by
  have pc : 0 < c := pa.trans_le ac
  rw [div_sub_div _ _ pa.ne' pc.ne', div_le_div_iff₀ (mul_pos pa pc) ph]
  linarith only [sq_nonneg (c-k*a),
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ac)]

/-- Amplify a copy by five children. Only the small interval is used. -/
theorem expansion (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2874/10000) :
    (109/100)*(b-a) ≤ (1/(1+a))^5 - (1/(1+b))^5 := by
  have hp : 0 ≤ b := ha.trans hab
  let x := 1/(1+a)
  let y := 1/(1+b)
  have py : 0 < y := by unfold y; positivity
  have hyx : y ≤ x := by unfold x y; gcongr
  have h0 : 5000/6437 ≤ y := by
    unfold y
    rw [le_div_iff₀ (by positivity)]
    linarith
  have high : 109/100 ≤ 5*y^6 := by
    calc
      _ ≤ (5:ℝ)*(5000/6437)^6 := by norm_num
      _ ≤ _ := by gcongr
  have same : x-y = (b-a)*x*y := by unfold x y; field_simp
  have bx : 0 ≤ b-a := sub_nonneg.mpr hab
  have px : 0 < x := py.trans_le hyx
  change _ ≤ x^5-y^5
  calc
    _ ≤ 5*y^6*(b-a) := mul_le_mul_of_nonneg_right high bx
    _ ≤ 5*y^4*(x-y) := by
      rw [same]
      linarith only [mul_nonneg (show 0 ≤ (b-a)*y^5 by positivity) (sub_nonneg.mpr hyx)]
    _ ≤ _ := by
      linarith only [mul_nonneg (sq_nonneg (x-y))
        (show 0 ≤ x^3+2*x^2*y+3*x*y^2+4*y^3 by positivity)]

/-- A bridged four-cycle tilts the second endpoint. The marker estimates
    are of q, r, t. In these units their errors add with factor at most 9. -/
theorem insertion (q r t joint e q' r' t' : ℝ)
    (tilt : (5+2*r)*t = 5*q+2*joint)
    (p : 0 ≤ r) (h : r ≤ 1) (p' : 0 ≤ t') (h' : t' ≤ 1)
    (x : |q'-q| ≤ e) (y : |r'-r| ≤ e) (z : |t'-t| ≤ e) :
    |(q'+r'-((5+2*r')*t'-5*q')/2) - (q+r-joint)| ≤ 9*e := by
  obtain ⟨x₁,x₂⟩ := abs_le.mp x
  obtain ⟨y₁,y₂⟩ := abs_le.mp y
  obtain ⟨z₁,z₂⟩ := abs_le.mp z
  have es : 0 ≤ e := by linarith
  have w : 0 ≤ 5+2*r := by positivity
  have m := mul_le_mul_of_nonneg_left y₁ p'
  have n := mul_le_mul_of_nonneg_left y₂ p'
  have s := mul_le_mul_of_nonneg_left z₁ w
  have u := mul_le_mul_of_nonneg_left z₂ w
  have a := mul_le_mul_of_nonneg_right h es
  have b := mul_le_mul_of_nonneg_right h' es
  apply abs_le.mpr
  constructor <;> linarith

#print axioms intercept
#print axioms spaced_width
#print axioms expansion
#print axioms insertion

end SpacedPrismFlags
