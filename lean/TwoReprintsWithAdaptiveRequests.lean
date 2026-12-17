import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! Fix the public randomness. The index i is a pair (old pins, transcript).
The second side can depend on both kinds of data. Its indicator, its signed
response and the majority character are included in x. A fake tape b for
the old answers selects a subset of the transcripts at every i. -/
namespace TwoReprintsWithAdaptiveRequests

open Finset
variable {I P B : Type*} [Fintype I] [Fintype P] [Fintype B]

/-- Average a paired bound over fake tapes. The selection probability
is used only once for the two reprints. -/
theorem sameTape (x w : I → ℚ) (r : B → ℚ) (sel : B → I → ℚ) (K : ℚ)
    (nr : ∀ b, 0 ≤ r b) (mass : ∑ b, r b = 1)
    (avg : ∀ i, w i = ∑ b, r b * sel b i)
    (per : ∀ b, ∑ i, sel b i * x i ≤ K) :
    ∑ i, w i * x i ≤ K := by
  calc
    _ = ∑ b, r b * ∑ i, sel b i * x i := by
      simp_rw [avg, sum_mul, mul_sum, mul_assoc]
      rw [sum_comm]
    _ ≤ ∑ b, r b * K := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (per b) (nr b)
    _ = K := by rw [← sum_mul, mass, one_mul]

/-- Charge each actual consistent path by the inverse probability of
its old prefix. The paired upper bound may have either sign. -/
theorem charge (a w : I → ℚ) (x : I → P → ℚ) (K : P → P → ℚ)
    (pos : ∀ i, 0 < w i)
    (paired : ∀ p q, ∑ i, w i * (x i p * x i q) ≤ K p q) :
    (∑ i, a i * ∑ p, x i p)^2 ≤
    (∑ i, (a i)^2 / w i) * ∑ p, ∑ q, K p q := by
  have sq : ∑ i, w i * (∑ p, x i p)^2 ≤ ∑ p, ∑ q, K p q := by
    calc
      _ = ∑ p, ∑ q, ∑ i, w i * (x i p * x i q) := by
        simp_rw [pow_two, sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro p _
        rw [sum_comm]
      _ ≤ _ := sum_le_sum fun p _ => sum_le_sum fun q _ => paired p q
  have ha (i : I) : 0 ≤ (a i)^2 / w i :=
    div_nonneg (sq_nonneg _) (pos i).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left sq (sum_nonneg fun i _ => ha i))
  apply sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun i _ => ha i
  · exact fun i _ => mul_nonneg (pos i).le (sq_nonneg _)
  · intro i _
    rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pos i).ne']

/-- Fix a pin setting. An old answer is fixed at a given node.
Both possible joint requests are retained. -/
inductive LogTree where
  | done
  | old (answer : Bool) (left right : LogTree)
  | joint (left right : LogTree)

def price : LogTree → ℕ
  | .done => 1
  | .old b l r => 2 * (if b then price r else price l)
  | .joint l r => price l + price r

def depth : LogTree → ℕ
  | .done => 0
  | .old _ l r | .joint l r => max (depth l) (depth r) + 1

theorem priceBound (t : LogTree) : price t ≤ 2 ^ depth t := by
  induction t with
  | done => simp [price, depth]
  | old b l r hl hr =>
    simp only [price, depth, pow_succ', Nat.mul_le_mul_left_iff (by decide : 0 < 2)]
    cases b
    · exact hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    · exact hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  | joint l r hl hr =>
    simp only [price, depth, pow_succ', two_mul]
    exact Nat.add_le_add
      (hl.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _)))
      (hr.trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))

end TwoReprintsWithAdaptiveRequests

#print axioms TwoReprintsWithAdaptiveRequests.sameTape
#print axioms TwoReprintsWithAdaptiveRequests.charge
#print axioms TwoReprintsWithAdaptiveRequests.priceBound
