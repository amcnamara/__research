import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A node with r original variables still to assign incurs work w (the
active menu count, omitting polynomial factors). All children with any
one remaining size together cost at most w before their own recursion.
Their remaining sizes drop by at least g. No independence of proposals
or success of any one activation is assumed.
-/
namespace NestedPublicCost
open Finset

theorem shifted_sum (a j : ℕ) (ha : j = 0 → a = 0) (n : ℕ) :
    (∑ u ∈ range n, (u-a).choose j) = (n-a).choose (j+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases h : a ≤ n
    · rw [show n+1-a = n-a+1 by omega, Nat.choose_succ_succ, add_comm]
    have p : 0 < j := by
      by_contra! e
      have := ha (by omega)
      omega
    rw [show n-a = 0 by omega, show n+1-a = 0 by omega,
      Nat.choose_eq_zero_of_lt p]
    simp

def profiles (g n D : ℕ) : ℕ :=
  ∑ j ∈ range (D+1), (n-(g-1)*j).choose j

theorem append (g n D : ℕ) (p : 0 < g) :
    profiles g n (D+1) = 1 + ∑ u ∈ range (n+1-g), profiles g u D := by
  unfold profiles
  rw [sum_range_succ', sum_comm (s := range (n+1-g))]
  simp only [Nat.choose_zero_right]
  rw [add_comm]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [shifted_sum _ j (fun e => by simp [e]), Nat.mul_succ]
  congr 1
  omega

variable {I : Type}

/-- The sum charges each occurrence of a reader, including different
parent histories with the same public current question. -/
def total (g : ℕ) (w r : I → ℕ) (ch : I → ℕ → Finset I) : ℕ → I → ℕ
  | 0, x => w x
  | D+1, x => w x +
    ∑ u ∈ range (r x + 1 - g), ∑ y ∈ ch x u, total g w r ch D y

theorem nested_price (g : ℕ) (pos : 0 < g) (w r : I → ℕ)
    (ch : I → ℕ → Finset I) (spent : ∀ x u, (∑ y ∈ ch x u, w y) ≤ w x)
    (deep : ∀ x u, ∀ y ∈ ch x u, r y = u) (D : ℕ) (x : I) :
    total g w r ch D x ≤ w x * profiles g (r x) D := by
  induction D generalizing x with
  | zero => simp [total, profiles]
  | succ D ih =>
    rw [total, append _ _ _ pos, Nat.mul_add, Nat.mul_one, mul_sum]
    apply Nat.add_le_add_left
    refine sum_le_sum fun u _ => ?_
    refine (sum_le_sum fun y hy => ih y).trans ?_
    refine le_trans ?_ (Nat.mul_le_mul_right (profiles g u D) (spent x u))
    rw [sum_mul]
    exact sum_le_sum fun y hy => le_of_eq (by rw [deep x u y hy])

/-- At a fixed level at most m−1 deletions occur. For each deletion we
follow just one least-supported index of m alternatives. -/
theorem from_deletions (nodes : Finset I) (w : I → ℕ) (m r : ℕ)
    (pos : 0 < m) (slots : nodes.card ≤ m)
    (light : ∀ x ∈ nodes, m * w x ≤ r) : (∑ x ∈ nodes, w x) ≤ r := by
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_sum]
  refine (sum_le_sum light).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact Nat.mul_le_mul_right r slots

#print axioms append
#print axioms nested_price
#print axioms from_deletions
end NestedPublicCost
