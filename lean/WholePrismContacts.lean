import Mathlib.Tactic

namespace WholePrismContacts

/-- One conditional vacancy A for a whole group. The three nonempty
    twin choices have combined odds r once that group is vacant. -/
theorem tilt_bounds {A r q : ℝ} (ha : 0 ≤ A) (ha' : A ≤ 1)
    (hr : 0 ≤ r) (hq : r ≤ q) :
    A ≤ A*(1+r)/(1+r*A) ∧ A*(1+r)/(1+r*A) ≤ A*(1+q)/(1+q*A) := by
  have h := hr.trans hq
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (mul_nonneg ha hr) (sub_nonneg.mpr ha')]
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hq)) (sub_nonneg.mpr ha')]

/-- The exponent is 1 - i/j when the input cap uses j/Q and the
    requested cap uses i/Q. This includes the limiting zero exponent. -/
theorem power_tilt {u q t : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hq : 0 < q) (ht : 0 ≤ t) (ht' : t < 1) :
    let y := min 1 (t / ((1-t)*q))
    u^t/(1+q*u) ≤ y^t/(1+q*y) := by
  have hp := mul_pos (sub_pos.mpr ht') hq
  rcases ht.eq_or_lt with eq | ht
  · subst t
    simp only [zero_div, min_eq_right zero_le_one, Real.rpow_zero, mul_zero, add_zero]
    exact one_div_le_one_div_of_le zero_lt_one (by nlinarith)
  let y := min 1 (t / ((1-t)*q))
  have hy : 0 < y := lt_min zero_lt_one (div_pos ht hp)
  have tangent := rpow_one_add_le_one_add_mul_self (s := u/y-1)
    (by linarith [div_pos hu hy]) ht.le ht'.le
  rw [show (1:ℝ)+(u/y-1) = u/y by ring, Real.div_rpow hu.le hy.le] at tangent
  have line : (1+t*(u/y-1))*(1+q*y) ≤ 1+q*u := by
    rcases le_total 1 (t / ((1-t)*q)) with e | e
    · have htq := (le_div_iff₀ hp).mp e
      dsimp only [y]
      rw [min_eq_left e, div_one]
      linarith only [mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr htq)]
    · have link : y*((1-t)*q) = t := by
        dsimp only [y]
        rw [min_eq_right e, div_mul_cancel₀ _ hp.ne']
      apply le_of_mul_le_mul_right _ hy
      rw [show (1+t*(u/y-1))*(1+q*y)*y =
            (y+t*(u-y))*(1+q*y) by field_simp]
      linarith only [congrArg (fun a => a*(u-y)) link]
  have h := (mul_le_mul_of_nonneg_right tangent (by positivity : 0 ≤ 1+q*y)).trans line
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ (by positivity) (by change 0 < 1+q*y; positivity)]
  exact h.trans_eq (mul_comm _ _)

#print axioms tilt_bounds
#print axioms power_tilt
end WholePrismContacts
