import EightLayerPrismWeights

/- Quantitative improvement of the weighted tangent for unit, six-child trees.
   The step uses a deficit at just one child. -/
namespace SevenContactDeficit

private theorem tangent (x t : ℝ) (hx : 0 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    x ^ t ≤ 1 + t * (x-1) := by
  simpa using rpow_one_add_le_one_add_mul_self (s := x-1) (by linarith) ht ht'

private theorem floor_power (x t : ℝ) (hx : 5/8 ≤ x) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    5/8 ≤ x ^ t := by
  exact le_trans (Real.self_le_rpow_of_le_one (by norm_num : (0:ℝ) ≤ 5/8)
    (by norm_num) ht') (Real.rpow_le_rpow (by norm_num) hx ht)

/-- A missing slot improves the multiplicative cone uniformly,
    including when the parent exponent takes its smallest value. -/
theorem missing (L U r t : ℝ) (p : 1/64 ≤ L) (q : L ≤ 1/40)
    (u : 4/5 ≤ U) (link : r*U*(1+L) = L*(1+U)) (hr : r ≤ t) :
    (1+L)*(1+U)^(-t) ≤ 1 - 1/512 := by
  have l₀ : 0 < L := by linarith
  have u₀ : 0 < U := by linarith
  have r₀ : 0 < r := by
    apply pos_of_mul_pos_left _ (show 0 ≤ U*(1+L) by positivity)
    rw [← mul_assoc, link]
    positivity
  have r₁ : 2*r ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < U*(1+L) by positivity)
    nlinarith only [link, mul_nonneg (sub_nonneg.mpr q) u₀.le, u, q]
  let s := Real.sqrt (1+U)
  have s₀ : 0 < s := by unfold s; positivity
  have sq : s^2 = 1+U := Real.sq_sqrt (by positivity)
  have hs : s ≤ 1+3*U/7 := by
    nlinarith only [sq, s₀, u₀, mul_nonneg u₀.le (show 0 ≤ 9*U-7 by linarith)]
  have eid : (1+U)*s⁻¹ = s := by rw [← sq]; field_simp; ring
  have he : (1+U)^(-r) = (s⁻¹)^(2*r) := by
    rw [show -r = -(1/2:ℝ)*(2*r) by ring, Real.rpow_mul (by positivity),
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  have h := Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 1+U by linarith) (neg_le_neg hr)
  rw [he] at h
  refine (mul_le_mul_of_nonneg_left (h.trans
    (tangent s⁻¹ (2*r) (by positivity) (by positivity) r₁)) (show 0 ≤ 1+L by positivity)).trans ?_
  apply le_of_mul_le_mul_left _ (show 0 < 1+U by positivity)
  have h₁ : (1+U)*(s⁻¹-1) ≤ -4*U/7 := by linarith only [eid, hs]
  linarith only [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*r*(1+L) by positivity), link,
    mul_le_mul_of_nonneg_right p (show 0 ≤ 1+U by positivity), u₀]

/-- x=l/L, y=u/U, a=U/(1+U), b=L/(1+L). One child with a deficit
    suffices since all other factors are at most one after normalization. -/
theorem propagate (x y a b t ρ δ : ℝ) (hx : 5/8 ≤ x) (hy : 0 ≤ y)
    (ha : 4/9 ≤ a) (ha' : a ≤ 1) (ht : 2/65 ≤ t) (ht' : t ≤ 1)
    (hp : 0 ≤ ρ) (hp' : ρ ≤ 1) (link : t*a*ρ = b) (hd : 0 ≤ δ)
    (cap : 1+b*(x-1) ≤ 2) (h : y ≤ (1-δ)*x^ρ) :
    (1+a*(y-1))^t ≤ (1-δ/256)*(1+b*(x-1)) := by
  have a₀ : 0 ≤ a := by linarith
  have t₀ : 0 ≤ t := by linarith
  have g := mul_le_mul_of_nonneg_left (floor_power x ρ hx hp hp') hd
  have aux : y ≤ 1+ρ*(x-1)-δ*(5/8) := by
    linarith only [g, h, tangent x ρ (by linarith) hp hp']
  have aux' := mul_le_mul_of_nonneg_left aux (mul_nonneg t₀ a₀)
  have gain := mul_le_mul_of_nonneg_right (mul_le_mul ht ha (by norm_num) t₀) hd
  refine (tangent _ _ (by nlinarith [mul_nonneg a₀ hy]) t₀ ht').trans ?_
  linarith only [aux', gain, hd, congrArg (fun z : ℝ => z*(x-1)) link,
    mul_le_mul_of_nonneg_right cap hd]

theorem root (l u L U K t δ : ℝ) (hl : 0 < L) (hu : 4/5 ≤ U)
    (t₀ : 0 ≤ t) (t₁ : t ≤ 1) (ht : t*U = K*L) (hd : 0 ≤ δ)
    (hx : 5/8 ≤ l/L) (h : u/U ≤ (1-δ)*(l/L)^t) :
    u-U ≤ K*(l-L) - δ/2 := by
  have g := mul_le_mul_of_nonneg_left (floor_power _ t hx t₀ t₁) hd
  have aux : u/U ≤ 1+t*(l/L-1)-δ*(5/8) := by
    linarith only [g, h, tangent _ t (by linarith only [hx]) t₀ t₁]
  rw [div_le_iff₀ (by linarith : 0 < U)] at aux
  have id : t*(l/L-1)*U = K*(l-L) := by
    rw [mul_right_comm, ht]
    field_simp
    ring
  linarith only [aux, id, mul_le_mul_of_nonneg_left hu hd]

/-- Use the earlier two-root lemma at the enlarged upper denominator. -/
theorem narrow (A B a c δ : ℝ) (p : 0 < A) (q : A ≤ B)
    (pa : 0 < a) (pc : 0 < c) (cap : c ≤ 3) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (h : A^2*(c-B+δ/2) ≤ B^2*(a-A)) :
    1/a - 1/c ≤ 1/A - 1/B - δ/126 := by
  have pe : 0 < c+δ/2 := by positivity
  have first := EightLayerPrismWeights.width A B a (c+δ/2) p q pa pe
    (by rw [show c+δ/2-B = c-B+δ/2 by ring]; exact h)
  have bound : c*(c+δ/2) ≤ 63 := by
    exact (mul_le_mul cap (show c+δ/2 ≤ 4 by linarith) pe.le (by norm_num)).trans (by norm_num)
  have gain : δ/126 ≤ 1/c - 1/(c+δ/2) := by
    rw [div_sub_div _ _ pc.ne' pe.ne', div_le_div_iff₀ (by norm_num) (mul_pos pc pe)]
    linarith only [mul_le_mul_of_nonneg_left bound hd]
  linarith only [first,gain]

/-- z=2^(-16j). A finite tree saves enough to pay both the excess
    of the regular bound over its limit and two dyadic errors. -/
theorem budget (z W Wd measured coin : ℝ) (hz : 0 < z)
    (h : Wd ≤ W+26*z/2^24) (gain : measured ≤ Wd-z/512/126)
    (pay : coin ≤ measured/2 + 2*z/2^20) : coin < W/2 := by
  linarith

#print axioms missing
#print axioms propagate
#print axioms root
#print axioms narrow
#print axioms budget

end SevenContactDeficit
