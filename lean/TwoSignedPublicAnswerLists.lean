import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- A true signed payoff T(i,j) on the left contributes -T(i,j) on
the right. An incorrect claim about the opposite bit negates this
payoff in the reported list. Each missed row costs its full degree. -/
namespace PublicAnswerLists
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def score (t : J → ℝ) (wrong : J → Bool) : ℝ :=
  ∑ j, if wrong j then -t j else t j

def cost (live : Bool) (wrong : J → Bool) : ℝ :=
  if live then 4 * ∑ j, if wrong j then (1:ℝ) else 0
  else 2 * (Fintype.card J : ℝ)

/-- Absolute unreported margin is bounded by the true signed margin
plus the observed errors or one missed row. -/
theorem row (t : J → ℝ) (live : Bool) (wrong : J → Bool)
    (bound : ∀ j, -1 ≤ t j) (best : live → 0 ≤ score t wrong) :
    |∑ j, t j| ≤ ∑ j, t j + cost live wrong := by
  unfold cost
  cases live
  · simp only [Bool.false_eq_true, if_false]
    have neg := sum_le_sum (s := univ) (fun j _ => bound j)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_neg, mul_one] at neg
    have h : 0 ≤ (Fintype.card J : ℝ) := by positivity
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp only [if_true]
    have neg : 0 ≤ score t wrong := best rfl
    have step (j : J) :
        (if wrong j then -t j else t j) ≤
        t j + 2*(if wrong j then (1:ℝ) else 0) := by
      split <;> linarith [bound j]
    have pay := sum_le_sum (s := univ) (fun j _ => step j)
    rw [sum_add_distrib, ← mul_sum] at pay
    unfold score at neg
    have h : 0 ≤ ∑ j, if wrong j then (1:ℝ) else 0 :=
      sum_nonneg fun _ _ => by split <;> norm_num
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem cancel (t : I → J → ℝ) (l : I → Bool) (r : J → Bool)
    (a : I → J → Bool) (b : J → I → Bool) (unit : ∀ i j, |t i j| ≤ 1)
    (left : ∀ i, l i → 0 ≤ score (t i) (a i))
    (right : ∀ j, r j → 0 ≤ score (fun i => -t i j) (b j)) :
    (∑ i, |∑ j, t i j|) + (∑ j, |∑ i, -t i j|) ≤
    (∑ i, cost (l i) (a i)) + ∑ j, cost (r j) (b j) := by
  have lhs := sum_le_sum (s := univ) fun i _ =>
    row (t i) (l i) (a i) (fun j => (abs_le.mp (unit i j)).1) (left i)
  have rhs := sum_le_sum (s := univ) fun j _ =>
    row (fun i => -t i j) (r j) (b j)
      (fun i => neg_le_neg (abs_le.mp (unit i j)).2) (right j)
  rw [sum_add_distrib] at lhs rhs
  simp only [sum_neg_distrib] at rhs ⊢
  rw [sum_comm (f := fun j i => t i j)] at rhs
  linarith

/-- Input moment conditions hold when averaging a fixed sign word
against the rows of a four-wise independent sign matrix. -/
theorem spread (z : I → ℝ) (n t : ℝ) (hn : 0 < n) (ht : 0 < t)
    (sq : t^2 = 3*n)
    (second : (∑ i, (z i)^2) = Fintype.card I * n)
    (fourth : (∑ i, (z i)^4) ≤ 3 * Fintype.card I * n^2) :
    (Fintype.card I : ℝ) * n ≤ t * ∑ i, |z i| := by
  have step (i : I) :
      3*t^2*(z i)^2 - (z i)^4 ≤ 2*t^3*|z i| := by
    have h : 0 ≤ |z i| * (|z i|-t)^2 * (|z i|+2*t) := by positivity
    have h2 : |z i|^2 = (z i)^2 := sq_abs _
    have h4 : |z i|^4 = (z i)^4 := by rw [show 4=2*2 from rfl, pow_mul, h2, pow_mul]
    rw [← h2, ← h4]
    linarith only [h]
  have bound := sum_le_sum (s := univ) (fun i _ => step i)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, second, pow_succ t 2, sq] at bound
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 6*n)
  linarith only [bound, fourth]

#print axioms row
#print axioms cancel
#print axioms spread

/-- Keep the actual unpaid margin on a search that returns no claim. -/
def loss (t : J → ℝ) (live : Bool) (wrong : J → Bool) : ℝ :=
  if live then cost true wrong else 2 * |∑ j, t j|

theorem refine_row (t : J → ℝ) (live : Bool) (wrong : J → Bool)
    (bound : ∀ j, -1 ≤ t j) (best : live → 0 ≤ score t wrong) :
    |∑ j, t j| ≤ ∑ j, t j + loss t live wrong := by
  cases live
  · simp only [loss, Bool.false_eq_true, if_false]
    linarith only [neg_le_abs (∑ j, t j)]
  exact row t true wrong bound best

theorem refined (t : I → J → ℝ) (l : I → Bool) (r : J → Bool)
    (a : I → J → Bool) (b : J → I → Bool) (unit : ∀ i j, |t i j| ≤ 1)
    (left : ∀ i, l i → 0 ≤ score (t i) (a i))
    (right : ∀ j, r j → 0 ≤ score (fun i => -t i j) (b j)) :
    (∑ i, |∑ j, t i j|) + (∑ j, |∑ i, -t i j|) ≤
    (∑ i, loss (t i) (l i) (a i)) +
      ∑ j, loss (fun i => -t i j) (r j) (b j) := by
  have lhs := sum_le_sum (s := univ) fun i _ =>
    refine_row (t i) (l i) (a i) (fun j => (abs_le.mp (unit i j)).1) (left i)
  have rhs := sum_le_sum (s := univ) fun j _ =>
    refine_row (fun i => -t i j) (r j) (b j)
      (fun i => neg_le_neg (abs_le.mp (unit i j)).2) (right j)
  rw [sum_add_distrib] at lhs rhs
  simp only [sum_neg_distrib] at rhs ⊢
  rw [sum_comm (f := fun j i => t i j)] at rhs
  linarith

theorem unpaid (t : I → ℝ) (s : Finset I) :
    (∑ i ∈ s, |t i|)^2 ≤ (s.card:ℝ) * ∑ i, (t i)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun i => |t i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, nsmul_eq_mul, mul_one] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => sq_nonneg (t i))

/-- All margin sums have been divided by K. Here a and b are the
unpaid sums on the separate sides and e is the total wrong count. -/
theorem missed (u a b e dl dr : ℝ) (hu : 0 < u)
    (tally : u ≤ 4*e + 2*(a+b)) (budget : 8*e ≤ u)
    (lhs : a^2 ≤ 3*u^2*dl) (rhs : b^2 ≤ 3*u^2*dr) :
    1/192 ≤ (dl+dr)/2 := by
  have mass : u ≤ 4*(a+b) := by linarith
  have high : u^2 ≤ (4*(a+b))^2 := by nlinarith
  apply le_of_mul_le_mul_left _ (by positivity : 0 < u^2)
  linarith only [lhs, rhs, high, sq_nonneg (a-b)]

#print axioms refined
#print axioms unpaid
#print axioms missed
end PublicAnswerLists
