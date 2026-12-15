import Mathlib.Tactic

/- Charged edges of an assignment for the two-ray rank-one game. -/
namespace RefereeAngleEdges

/-- Magnitudes of unrelated local isometry entries can use the same weight. -/
theorem entry (x y w u v : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    x*y*w*(u*v) ≤ x*y*w*((u^2+v^2)/2) := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [sq_nonneg (u-v)]

/-- The cost of a mismatch pays both terms, even for different amplitudes. -/
theorem mismatch (x y n ρ a b : ℝ) (hn : 0 ≤ n) (hr : ρ ≤ 1)
    (ha : a ≤ n*ρ) (hb : -(n*ρ) ≤ b) :
    n*(x^2*a-y^2*b) ≤ n^2*(x^2+y^2-2*(1-ρ)*x*y) := by
  calc
    _ ≤ n*(x^2*(n*ρ)-y^2*(-(n*ρ))) := by
      exact mul_le_mul_of_nonneg_left
        (sub_le_sub (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) hn
    _ ≤ _ := by
      have h := mul_nonneg (mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hr))
        (sq_nonneg (x-y))
      linarith only [h]

/-- A matched label pays a first variation with coefficient u.
    r is a bound on the unscaled second-order remainder coefficient. -/
theorem agree (x y n u d r : ℝ) (hn : 0 ≤ n)
    (h : d ≤ 2*x*u*(x-y) + r*(x-y)^2) :
    n*d ≤ (n^2+n*r)*(x-y)^2+x^2*u^2 := by
  linarith only [mul_le_mul_of_nonneg_left h hn, sq_nonneg (n*(x-y)-x*u)]

/-- Sum different local assignments against the average of their two
    squared moduli. The second sum can be arbitrarily larger than the first
    side's occupied support because of zero padding. -/
theorem charge {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (f g p : ι → ℝ)
    (e : ι → ι → ℝ) (n c : ℝ) (hw : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, ∑ j, w i j = 1) (hc : ∀ j, ∑ i, w i j = 1)
    (h : ∀ i j, n*(f i-g j) ≤ c*e i j+p i) (out : ∑ j, g j = 0) :
    n*∑ i, f i ≤ c*(∑ i, ∑ j, w i j*e i j)+∑ i, p i := by
  have row (b : ι → ℝ) : (∑ i, ∑ j, w i j*b i) = ∑ i, b i := by
    simp_rw [← Finset.sum_mul, hr, one_mul]
  have col : (∑ i, ∑ j, w i j*g j) = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hc, one_mul, out]
  have hs : (∑ i, ∑ j, n*(w i j*f i-w i j*g j)) ≤
      ∑ i, ∑ j, (c*(w i j*e i j)+w i j*p i) := by
    refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
    linarith only [mul_le_mul_of_nonneg_left (h i j) (hw i j)]
  simpa only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    row, col, sub_zero] using hs

/-- Local edge contribution for two neighboring levels. -/
theorem jump (x y : ℝ) : x^2+y^2 - 2*x*y = (x-y)^2 := by ring

/-- The actual scale in the linearization error can diverge even on a
    single smooth test if the referee rays vary. -/
theorem residual (k c : ℝ) (hk : 0 < k) (hc : c < 1) :
    (-1/k - (c-1)/k)/(2*(1-c)/k) = -c/(2*(1-c)) := by
  have h : 1-c ≠ 0 := (sub_pos.mpr hc).ne'
  field_simp
  ring

end RefereeAngleEdges

#print axioms RefereeAngleEdges.entry
#print axioms RefereeAngleEdges.mismatch
#print axioms RefereeAngleEdges.agree
#print axioms RefereeAngleEdges.charge
#print axioms RefereeAngleEdges.jump
#print axioms RefereeAngleEdges.residual
