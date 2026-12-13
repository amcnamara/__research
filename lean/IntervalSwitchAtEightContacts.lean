import Mathlib.Tactic

namespace IntervalSwitchAtEightContacts

/-- Once a common nonnegative slope is available, arbitrary upper weights
    are allowed. The lower weights can be rescaled independently of them. -/
theorem weighted {ι : Type*} [Fintype ι] (a b x y : ι → ℝ) (c : ℝ)
    (hc : 0 ≤ c) (rows : ∀ i, c * (a i*x i) ≤ b i*y i)
    (upper : 0 ≤ ∑ i, a i*x i) : 0 ≤ ∑ i, b i*y i := by
  have u := mul_nonneg hc upper
  rw [Finset.mul_sum] at u
  exact u.trans (Finset.sum_le_sum fun i _ => rows i)

/-- Each row has an upper residual x and a lower residual y. Only pairs
    of strictly negative y and strictly positive x can obstruct a slope. -/
theorem common {ι : Type*} [Fintype ι] [Nonempty ι] (x y : ι → ℝ)
    (both : ∀ i, 0 ≤ x i → 0 ≤ y i)
    (cross : ∀ i j, y i < 0 → 0 < x j → y j * x i ≤ y i * x j) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, c * x i ≤ y i := by
  let bound := fun i => if y i < 0 then y i / x i else (0:ℝ)
  obtain ⟨i, _, h⟩ := Finset.univ.exists_max_image bound Finset.univ_nonempty
  have neg : ∀ j, y j < 0 → x j < 0 := by
    intro j hj
    exact lt_of_not_ge (fun hn => (not_le_of_gt hj) (both j hn))
  have nonneg : 0 ≤ bound i := by
    unfold bound
    split_ifs with hi
    · exact (div_pos_of_neg_of_neg hi (neg i hi)).le
    · exact le_rfl
  refine ⟨bound i,nonneg,?_⟩
  intro j
  by_cases hy : y j < 0
  · apply (div_le_iff_of_neg (neg j hy)).mp
    simpa [bound,hy] using h j (Finset.mem_univ j)
  have yp := le_of_not_gt hy
  by_cases hx : 0 < x j
  · unfold bound
    split_ifs with hi
    · rw [div_mul_eq_mul_div]
      exact (div_le_iff_of_neg (neg i hi)).mpr (cross i j hi hx)
    · simpa using yp
  · exact (mul_nonpos_of_nonneg_of_nonpos nonneg (le_of_not_gt hx)).trans yp

/-- Tangent lower estimate for the vacancy bound on a convex segment. -/
theorem tangent {a c m x : ℝ} (ha : 0 < a) (hc : c ≤ 0)
    (hm : 0 < a+c*m) (hx : 0 < a+c*x) :
    m/(a+c*m) + (x-m)*a/(a+c*m)^2 ≤ x/(a+c*x) := by
  have eq : x/(a+c*x) - (m/(a+c*m) + (x-m)*a/(a+c*m)^2) =
      (-c)*a*(x-m)^2 / ((a+c*m)^2*(a+c*x)) := by
    field_simp
    ring
  rw [← sub_nonneg,eq]
  have : 0 ≤ -c := by linarith
  positivity

/-- The two intervals need not share endpoint optimizers. -/
theorem intersect {l u L U r w : ℝ}
    (left : ∀ t, t ≤ u → t ≤ r → t-w ≤ l)
    (right : ∀ t, t ≤ U → r ≤ t → t-w ≤ L) :
    min u U - max l L ≤ w := by
  rcases le_total (min u U) r with h | h
  · linarith [left _ (min_le_left u U) h, le_max_left l L]
  · linarith [right _ (min_le_right u U) h, le_max_right l L]

#print axioms weighted
#print axioms common
#print axioms tangent
#print axioms intersect
end IntervalSwitchAtEightContacts
