import SpacedPrismFlags

namespace TwoClosedPrismOrbits

/-- Check the polynomial for a higher corner at the cheaper slope.
    The coefficients used here are rational, including k,A,b. -/
theorem pair (k A b s x u y v : ℝ)
    (ha : 0 < A*k*(x-y))
    (test : (b*(k-1) - k*u + v - A*x + A*k*y)^2 ≤
      4*(A*k*(x-y))*(u-v)) :
    (k*s-1)*(u-A*s*x) + (1-s)*(v-A*(k*s)*y) ≤ (k-1)*s*b := by
  let a := A*k*(x-y)
  let c := b*(k-1) - k*u + v - A*x + A*k*y
  have good : 0 ≤ a*s^2+c*s+(u-v) := by
    apply nonneg_of_mul_nonneg_right _ (show 0 < 4*a by unfold a; positivity)
    change c^2 ≤ 4*a*(u-v) at test
    linarith only [sq_nonneg (2*a*s+c), test]
  unfold a c at good
  linarith only [good]

/-- For a smaller first corner, the total remainder is the two diagonal
    slacks and an additional nonnegative term. -/
theorem ordered (k A b s x u y v : ℝ)
    (hk : 1 ≤ k*s) (hs : s ≤ 1) (pa : 0 ≤ A) (xy : x ≤ y)
    (hu : u-A*x ≤ b) (hv : v-A*y ≤ b) :
    (k*s-1)*(u-A*s*x) + (1-s)*(v-A*(k*s)*y) ≤ (k-1)*s*b := by
  have p := sub_nonneg.mpr hk
  have q := sub_nonneg.mpr hs
  linarith only [mul_le_mul_of_nonneg_left hu p, mul_le_mul_of_nonneg_left hv q,
    mul_nonneg (mul_nonneg p q) (mul_nonneg pa (sub_nonneg.mpr xy))]

variable {I : Type} [Fintype I] [Nonempty I]

/-- p and r are the two normalized suffix distributions. The choice of
    i and j is free. All comparisons at s and k*s imply the bound on means. -/
theorem mixture (k A b s : ℝ) (x y p r : I → ℝ)
    (hk : 1 < k) (hs : 0 < s) (hp : ∑ i, p i = 1) (hr : ∑ i, r i = 1)
    (band : ∀ i, s*r i ≤ p i ∧ p i ≤ k*s*r i)
    (corner : ∀ i j, (k*s-1)*(y i-A*s*x i) + (1-s)*(y j-A*(k*s)*x j)
        ≤ (k-1)*s*b) :
    (∑ i, r i*y i) ≤ A * (∑ i, p i*x i) + b := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun t => y t-A*s*x t) Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
    (fun t => y t-A*(k*s)*x t) Finset.univ_nonempty
  let c := y i-A*s*x i
  let d := y j-A*(k*s)*x j
  have bound : (∑ t, (k-1)*s*(r t*y t - A*(p t*x t))) ≤
      ∑ t, ((k*s*r t - p t)*c + (p t - s*r t)*d) := by
    refine Finset.sum_le_sum fun t ht => ?_
    unfold c d
    linarith only [mul_le_mul_of_nonneg_left (hi t ht) (sub_nonneg.mpr (band t).2),
      mul_le_mul_of_nonneg_left (hj t ht) (sub_nonneg.mpr (band t).1)]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp, hr] at bound
  unfold c d at bound
  apply le_of_mul_le_mul_left _ (mul_pos (sub_pos.mpr hk) hs)
  linarith only [bound,corner i j]

theorem width (a c : ℝ) (pa : 1 ≤ a) (ac : a ≤ c)
    (both : c-1 ≤ (9/4)^2*(a-1) + 2*(461/1000)) :
    (1/a - 1/c)/2 + 2/4096 < 2493/10000 := by
  have hh : 0 < (9/4:ℝ)^2 - 1 - 2*(461/1000) := by norm_num
  have line : c ≤ (9/4)^2*a - ((9/4)^2 - 1 - 2*(461/1000)) := by linarith
  have h := SpacedPrismFlags.spaced_width _ _ _ _ (by linarith) ac hh line
  linarith only [h]

theorem single (a c : ℝ) (pa : 1 ≤ a) (ac : a ≤ c)
    (one : c-1 ≤ 4*(a-1) + 123/124) :
    (1/a - 1/c)/2 + 2/4096 < 2495/10000 := by
  have hh : 0 < (2:ℝ)^2 - 1 - 123/124 := by norm_num
  have line : c ≤ 2^2*a - (2^2 - 1 - 123/124) := by linarith
  have h := SpacedPrismFlags.spaced_width _ _ _ _ (by linarith) ac hh line
  linarith only [h]

#print axioms pair
#print axioms ordered
#print axioms mixture
#print axioms width
#print axioms single
end TwoClosedPrismOrbits
