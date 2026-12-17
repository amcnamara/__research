import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Scalar loss and the half-support comparison for a quadratic parity. -/

open Finset
namespace PerturbedScore

theorem peak (u v t : ℝ) (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v)
    (hv' : v ≤ 1) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |u^2 - (v-t*u)^2/2| ≤ 1-(v-t)^2/4 := by
  have htu : t*u ≤ 1 := by nlinarith
  have hp : (v-t*u)^2 ≤ 1 := by nlinarith [mul_nonneg ht hu]
  have hq : (v-t)^2 ≤ 1 := by nlinarith
  have hr : (t*(1-u))^2 ≤ (1-u)^2 := by
    have htq : t^2 ≤ 1 := by nlinarith
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) htq
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg u]
  · nlinarith [sq_nonneg (v-t*u+t*(1-u))]

/-- Every permutation has a pair of good ends, including translations
by any direction of the affine Fourier support. -/
theorem two {I : Type*} [Fintype I] (w : I → ℝ) (t : ℝ)
    (bound : ∀ i, w i ≤ 1)
    (high : (Fintype.card I : ℝ) * (1+t) < 2 * ∑ i, w i)
    (p : Equiv.Perm I) : ∃ i, t < w i ∧ t < w (p i) := by
  by_contra no
  have pair (i : I) : w i + w (p i) ≤ 1+t := by
    by_cases h : w i ≤ t
    · linarith [bound (p i)]
    · have hn : w (p i) ≤ t :=
        le_of_not_gt fun h' => no ⟨i, lt_of_not_ge h, h'⟩
      linarith [bound i]
  have total := sum_le_sum (s := univ) (fun i _ => pair i)
  rw [sum_add_distrib, Equiv.sum_comp p w, sum_const, card_univ, nsmul_eq_mul] at total
  linarith

def hit (a b : Bool) : ℕ := if a != b then 1 else 0

/-- Translating an independent two-bit input of the selector gives the
four linear votes, counted here in disagreement units. -/
theorem selector (x y u v : Bool) :
    (∑ a : Bool, ∑ b : Bool, hit (x != (a && b)) (y != ((a != u) && (b != v)))) =
      hit x y + hit x (y != u) + hit x (y != v) + hit x ((y != u) != v) := by
  cases x <;> cases y <;> cases u <;> cases v <;> decide

#print axioms peak
#print axioms two
#print axioms selector

end PerturbedScore
