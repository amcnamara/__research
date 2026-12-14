import Mathlib.Tactic

namespace PivotPairsInAShortenedDemandSpace

variable {F : Type*} [Field F] {I : Type*} [Fintype I] [DecidableEq I]

def point (F : Type*) [Field F] (i : I) : I → F := fun j => if i = j then 1 else 0

/-- One linear compatibility condition on the free columns of a single
    block needs only vectors on two free columns. -/
theorem pairs (f : I → F) (p : I) (v : I → F)
    (hv : ∑ i, v i * f i = 0) :
    v = ∑ i, v i • (point F i - (f i / f p) • point F p) := by
  have h : ∑ i, v i * (f i / f p) = 0 := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, hv, zero_div]
  simp_rw [smul_sub, smul_smul]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, h, zero_smul, sub_zero]
  funext j
  simp [Finset.sum_apply, point]

theorem pairFits (f : I → F) (p : I) (hp : f p ≠ 0) (j : I) :
    ∑ i, (point F j - (f j / f p) • point F p) i * f i = 0 := by
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib]
  simp [point, hp]

/-- Three surviving shifts leave no proper degree-three mixture. -/
theorem shifts (a b x y : F) (one : a+b = 1)
    (first : y = a*x + b*x^3) (second : y^2 = a*x^2 + b*x^6)
    (dist : x^3 ≠ x) : y = x ∨ y = x^3 := by
  have h : a * b * (x^3-x)^2 = 0 := by
    linear_combination (a*x^2 + b*x^6) * one - second + (y+a*x+b*x^3) * first
  have hz := (mul_eq_zero.mp h).resolve_right (pow_ne_zero 2 (sub_ne_zero.mpr dist))
  rcases mul_eq_zero.mp hz with ha | hb
  · rw [ha, zero_add] at one
    right
    simpa [ha, one] using first
  · rw [hb, add_zero] at one
    left
    simpa [hb, one] using first

theorem supportBound {m active weight : ℕ} (hm : 0 < m)
    (many : 11 ≤ active) (charge : active*m ≤ 10*weight) : m < weight := by
  have := Nat.mul_le_mul_right m many
  omega

#print axioms pairs
#print axioms pairFits
#print axioms shifts
#print axioms supportBound
end PivotPairsInAShortenedDemandSpace
