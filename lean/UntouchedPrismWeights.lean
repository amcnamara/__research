import Mathlib.Tactic

namespace UntouchedPrismWeights

/-- When the lower vacancy falls below its breakpoint, the upper drops faster.
Here w = 1 - p/P, y = q/Q and d+1 is the normalized steep slope. -/
theorem one_factor {w y d : ℝ} (hw : 0 ≤ w) (hd : 0 ≤ d)
    (hy : y ≤ 1 - (1+d)*w) :
    y*(1+d*w+d*(1+d)/2*w^2) ≤ 1-w := by
  let c := d*(1+d)/2
  have hc : 0 ≤ c := by unfold c; positivity
  refine (mul_le_mul_of_nonneg_right hy (by positivity)).trans ?_
  change (1 - (1+d)*w)*(1+d*w+c*w^2) ≤ 1-w
  have eq : 2*c = d*(1+d) := by unfold c; ring
  linarith only [show 0 ≤ c*w^2+(1+d)*c*w^3 by positivity,
    congrArg (fun z => z*w^2) eq]

theorem ratio_product {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (ha1 : a ≤ 1) (hb1 : b ≤ 1) :
    let T := fun w => 1+d*w+d*(1+d)/2*w^2
    T (a+b-a*b) ≤ T a * T b := by
  dsimp
  let c := d*(1+d)/2
  have hc : 0 ≤ c := by unfold c; positivity
  have aux : 0 ≤ (d+2)*(a+b)+(c-1)*a*b := by
    have h₁ : 0 ≤ a*(1-b) := mul_nonneg ha (sub_nonneg.mpr hb1)
    have h₂ : 0 ≤ b*(1-a) := mul_nonneg hb (sub_nonneg.mpr ha1)
    linarith only [h₁,h₂,show 0 ≤ d*(a+b)+c*a*b+a+b+a*b by positivity]
  have ident :
      (1+d*a+c*a^2)*(1+d*b+c*b^2) - (1+d*(a+b-a*b)+c*(a+b-a*b)^2) =
       c*a*b*((d+2)*(a+b)+(c-1)*a*b) := by unfold c; ring
  exact sub_nonneg.mp (ident.symm ▸ mul_nonneg (show 0 ≤ c*a*b by positivity) aux :
    0 ≤ (1+d*a+c*a^2)*(1+d*b+c*b^2) - (1+d*(a+b-a*b)+c*(a+b-a*b)^2))

/-- Once a slope works on every row, the same proof works for an arbitrary
multiset of legal keys. m and n are unnormalized measures on the same rows. -/
theorem transport {ι : Type} (s : Finset ι) (m n p q l u : ι → ℝ) (z w a : ℝ)
    (ha : 0 ≤ a)
    (top : z * (∑ i ∈ s, m i * (1+q i*l i)) ≤ ∑ i ∈ s, m i*q i)
    (each : ∀ i ∈ s, a*m i*(q i-z*(1+q i*l i)) ≤
      n i*(p i-(z-w)*(1+p i*u i))) :
    (z-w) * (∑ i ∈ s, n i*(1+p i*u i)) ≤ ∑ i ∈ s, n i*p i := by
  have agg := Finset.sum_le_sum each
  have hn : 0 ≤ a*((∑ i ∈ s, m i*q i)-z*(∑ i ∈ s, m i*(1+q i*l i))) :=
    mul_nonneg ha (sub_nonneg.mpr top)
  apply sub_nonneg.mp
  refine hn.trans ?_
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  simpa only [mul_sub, mul_assoc, mul_left_comm, mul_comm] using agg

#print axioms one_factor
#print axioms ratio_product
#print axioms transport

end UntouchedPrismWeights
