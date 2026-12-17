import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! On common eigenspaces of two neighboring lists, a discrepancy of
first accepting indices is paid for by an outlying test. Each side pays
the cost on its own ray, not on an average of unrelated rays. -/

namespace LocalPolarTests
open Finset

variable {ι : Type*} [LinearOrder ι]

theorem outlying (s t : Finset ι) (i j : ι) (hi : i ∈ s)
    (h : ∀ x ∈ t, j ≤ x) (hij : i < j) : i ∈ s \ t := by
  exact mem_sdiff.mpr ⟨hi, fun hit => (not_lt_of_ge (h i hit)) hij⟩

variable {Ω : Type*}

def cost (s : Finset Ω) (v : Ω → ℝ) : ℝ := ∑ x ∈ s, v x

/-- The second ray has mass a, the first has mass b. -/
theorem price (s : Finset Ω) (i j : Ω → ι) (a b c : Ω → ℝ) (t u : ℝ)
    (h : ∀ x ∈ s, 2*|c x| ≤ t * a x + u * b x)
    (h' : ∀ x ∈ s, 2*|c x| ≤ t * b x + u * a x) :
    2 * |cost s c - cost (s.filter fun x => i x = j x) c| ≤
      t * (cost (s.filter fun x => i x < j x) a +
           cost (s.filter fun x => j x < i x) b) +
      u * (cost (s.filter fun x => i x < j x) b +
           cost (s.filter fun x => j x < i x) a) := by
  unfold cost
  rw [sum_filter, sum_filter, sum_filter, sum_filter, sum_filter, ← sum_sub_distrib,
      ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by norm_num)) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro x hx
  rcases lt_trichotomy (i x) (j x) with hij | hij | hij
  · simpa only [if_neg (ne_of_lt hij), if_pos hij, if_neg (not_lt_of_ge hij.le),
      sub_zero, add_zero] using h x hx
  · simp [hij]
  · simpa only [if_neg (ne_of_gt hij), if_pos hij, if_neg (not_lt_of_ge hij.le),
      sub_zero, zero_add] using h' x hx

end LocalPolarTests
#print axioms LocalPolarTests.outlying
#print axioms LocalPolarTests.price
