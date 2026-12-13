import SpacedPrismFlags

namespace TwoUnitPrismLayers

open Finset

private theorem amgm (q : Fin 5 → ℝ) (pos : ∀ i, 0 ≤ q i) :
    ∏ i, q i ≤ ((∑ i, q i) / 5)^5 := by
  have b := Real.geom_mean_le_arith_mean univ (fun _ : Fin 5 => (1 : ℝ)) q
    (by intros; norm_num) (by norm_num) (fun i _ => pos i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul,
    Real.rpow_one] at b
  have h := pow_le_pow_left₀ (Real.rpow_nonneg (prod_nonneg fun i _ => pos i) _) b 5
  rw [Real.rpow_inv_natCast_pow (prod_nonneg fun i _ => pos i) (by decide : (5:ℕ) ≠ 0)] at h
  exact h

/-- If upper child odds y are at most s times lower odds x, let p be the
    lower vacancy and q the upper. Missing children use x=y=0. -/
theorem factor (s x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (h : y ≤ s*x) :
    (1/(1+x))/(1/(1+y)) + (s-1)*(1/(1+x)) ≤ s := by
  have pos : 0 < 1+x := by positivity
  have py : 0 < 1+y := by positivity
  field_simp
  rw [div_le_iff₀ pos]
  linarith

private theorem means (p q : Fin 5 → ℝ) (s : ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (ratio : ∀ i, q i/p i + (s-1)*q i ≤ s) :
    ∃ w z : ℝ, 0 ≤ w ∧ 0 ≤ z ∧
      (∏ i, q i) ≤ w^5 ∧ (∏ i, q i) ≤ (∏ i, p i)*z^5 ∧ z+(s-1)*w ≤ s := by
  let f i := q i/p i
  have fp : ∀ i, 0 ≤ f i := fun i => (div_pos (hq i) (hp i)).le
  refine ⟨(∑ i, q i)/5, (∑ i, f i)/5,
    div_nonneg (sum_nonneg fun i _ => (hq i).le) (by norm_num),
    div_nonneg (sum_nonneg fun i _ => fp i) (by norm_num),
    amgm _ (fun i => (hq i).le), ?_, ?_⟩
  · have h := amgm f fp
    unfold f at h
    rw [prod_div_distrib, div_le_iff₀ (prod_pos fun i _ => hp i), mul_comm] at h
    exact h
  · have m := sum_le_sum (s := univ) fun i _ => ratio i
    rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at m
    unfold f
    linarith

/-- t is the geometric mean of lower vacancies. This bounds the upper
    product near its right end. -/
theorem upper (p q : Fin 5 → ℝ) (s t : ℝ) (hs : 1 ≤ s) (ht : 0 ≤ t)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (ratio : ∀ i, q i/p i + (s-1)*q i ≤ s)
    (h : ∏ i, p i = t^5) :
    ∏ i, q i ≤ (s*t/(1+(s-1)*t))^5 := by
  obtain ⟨w,z,hw,hz,a,b,c⟩ := means p q s hp hq ratio
  have hs' := sub_nonneg.mpr hs
  have pos : 0 < 1+(s-1)*t := by positivity
  rcases le_total w (t*z) with d|d
  · apply a.trans
    apply pow_le_pow_left₀ hw
    rw [le_div_iff₀ pos]
    linarith only [d,mul_le_mul_of_nonneg_left c ht]
  · rw [h, ← mul_pow] at b
    apply b.trans
    apply pow_le_pow_left₀ (mul_nonneg ht hz)
    rw [le_div_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_left d (mul_nonneg hs' ht),
      mul_le_mul_of_nonneg_left c ht]

/-- t is now the geometric mean of upper vacancies. This bounds the lower
    product away from zero when the upper product is large. -/
theorem lower (p q : Fin 5 → ℝ) (s t : ℝ) (hs : 1 ≤ s)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
    (ratio : ∀ i, q i/p i + (s-1)*q i ≤ s)
    (h : ∏ i, q i = t^5) :
    t^5 ≤ (∏ i, p i)*(s-(s-1)*t)^5 := by
  obtain ⟨w,z,hw,hz,a,b,c⟩ := means p q s hp hq ratio
  rw [h] at a b
  have d : t ≤ w := by
    by_contra! violation
    exact (not_lt.mpr a) (pow_lt_pow_left₀ violation hw (by decide))
  apply b.trans
  apply mul_le_mul_of_nonneg_left _ (prod_pos (fun i _ => hp i)).le
  apply pow_le_pow_left₀ hz
  linarith only [c,mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hs)]

/-- The extra two levels add a quadratic upper bound on endpoint odds. -/
theorem quadratic (l u : Fin 5 → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hu : ∀ i, 0 ≤ u i)
    (point : ∀ i, (1+u i)^2 ≤ (59/20) * (1+l i)) :
    (∏ i, 1/(1+l i)) ≤ 224 * (∏ i, 1/(1+u i))^2 := by
  calc
    _ ≤ ∏ i, ((59/20)*((1/(1+u i))^2)) := by
      apply prod_le_prod
      · intro i _
        have := hl i
        positivity
      · intro i _
        have h1 := hl i
        have h2 := hu i
        have := point i
        field_simp
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
    _ ≤ _ := by
      rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      norm_num

theorem width (a c : ℝ) (pa : 1 ≤ a) (ac : a ≤ c)
    (both : c-1 ≤ (11/5)^2*(a-1) + 19/20) :
    (1/a - 1/c)/2 + 2/4096 < 2497/10000 := by
  have hh : 0 < (11/5:ℝ)^2 - 1 - 19/20 := by norm_num
  have line : c ≤ (11/5)^2*a - ((11/5)^2 - 1 - 19/20) := by linarith
  have b := SpacedPrismFlags.spaced_width _ _ _ _ (by linarith) ac hh line
  linarith only [b]

#print axioms factor
#print axioms upper
#print axioms lower
#print axioms quadratic
#print axioms width

end TwoUnitPrismLayers
