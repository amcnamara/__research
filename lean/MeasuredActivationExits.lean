import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/- A one-sided bound on any measured stop event, then all four clocks.
No assertion of correctness is made on a dead or a flexible query. -/
namespace MeasuredActivationExits

theorem conditioned {x y a b u v h : ℝ}
    (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (e : (1 - a) * x + a * u ≤ (1 - b) * y + b * v + h) :
    x ≤ y + (a + b) + h := by
  nlinarith [mul_nonneg ha (sub_nonneg.mpr hx.2), mul_nonneg ha hu.1,
    mul_nonneg hb hy.1, mul_nonneg hb (sub_nonneg.mpr hv.2)]

/-- Locations are indexed by which half is live. The two error
bounds have opposite answers on different forced corners. -/
structure Edges (e : Bool → Bool → Bool → ℝ) (d : ℝ) : Prop where
  first : ∀ i j b, e i j b ≤ e (!i) j b + d
  second : ∀ i j b, e i j b ≤ e i (!j) b + d

theorem early {e : Bool → Bool → Bool → ℝ} {d p : ℝ}
    (h : Edges e d)
    (wrongZero : e false true false ≤ 1-p)
    (wrongOne : e true false true ≤ 1-p)
    (i j : Bool) :
    e i j false + e i j true ≤ 2*(1-p) + 2*d := by
  have a := h.second false false false
  have b := h.first false false true
  have c := h.first false true true
  have f := h.second true true true
  have g := h.second true false false
  have k := h.first true true false
  simp only [Bool.not_true, Bool.not_false] at a b c f g k
  cases i <;> cases j <;> linarith

theorem expectedCost {p d spent lower late : ℝ}
    (h : 1 - late ≤ 2*(1-p) + 2*d)
    (cost : lower*late ≤ spent) (nonneg : 0 ≤ lower) :
    lower * (2*p - 1 - 2*d) ≤ spent := by
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith) nonneg) cost

/-- The dual for one query supplies the intermediate balanced law.
The two zero-label events on the left belong to different experiments. -/
theorem deadCeiling {d₀ d₁ p w z₀ z₁ : ℝ}
    (h₀ : (1-w)*d₀ + w*z₀ ≤ 1-p)
    (h₁ : (1-w)*d₁ + w*z₁ ≤ 1-p)
    (nz : 0 ≤ w) (z : 0 ≤ z₀ ∧ 0 ≤ z₁) :
    (1-w)*(d₀+d₁) ≤ 2*(1-p) := by
  nlinarith [mul_nonneg nz z.1, mul_nonneg nz z.2]

/-- Minimum rejection probability occurs at one hit or all hits. -/
theorem hits {r m : ℝ} (lo : 1 ≤ r) (hi : r ≤ m) :
    4*m ≤ 4*r*(m+1-r) := by
  nlinarith [mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)]

#print axioms MeasuredActivationExits.conditioned
#print axioms MeasuredActivationExits.early
#print axioms MeasuredActivationExits.expectedCost
#print axioms MeasuredActivationExits.deadCeiling
#print axioms MeasuredActivationExits.hits

end MeasuredActivationExits
