import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A nonnegative draw for a reflection in a uniform affine fibre. -/
namespace AffineMirrorDraw

theorem ticket (x y z : ℝ) (hx : 1 ≤ x) (hx' : x ≤ 5 / 3)
    (hy : 1 ≤ y) (hy' : y ≤ 5 / 3) (hz : 1 ≤ z) (hz' : z ≤ 5 / 3) :
    0 ≤ (2*y-x)*(2*z-x) ∧ (2*y-x)*(2*z-x) ≤ 6 := by
  have ha : 0 ≤ 2*y-x := by linarith
  have hb : 0 ≤ 2*z-x := by linarith
  refine ⟨mul_nonneg ha hb, ?_⟩
  have upper := mul_le_mul (show 2*y-x ≤ 7/3 by linarith)
    (show 2*z-x ≤ 7/3 by linarith) hb (by linarith : (0:ℝ) ≤ 7/3)
  linarith

variable {α : Type*} (s : Finset α) (f : α → ℝ) (a : ℝ)

theorem product_ticket (avg : ∑ i ∈ s, f i = (s.card : ℝ) * a) (x : ℝ) :
    (∑ y ∈ s, ∑ z ∈ s, (2*f y-x)*(2*f z-x)) =
       (s.card : ℝ)^2 * (2*a-x)^2 := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp [Finset.sum_sub_distrib, ← Finset.mul_sum, avg]
  ring

theorem mass (avg : ∑ i ∈ s, f i = (s.card : ℝ) * a) :
    ∑ i ∈ s, (2*a-f i)^2 = ∑ i ∈ s, (f i)^2 := by
  simp_rw [show ∀ i, (2*a-f i)^2 = (4*a^2 - 4*a*f i) + (f i)^2 from
    fun i => by ring]
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, avg]
  ring

#print axioms ticket
#print axioms product_ticket
#print axioms mass
end AffineMirrorDraw
