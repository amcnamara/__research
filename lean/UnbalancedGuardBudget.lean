import Mathlib.Tactic

/- Count actual unrestricted branches. The literal volume of a leaf, including
   a failed search or a binary component, is independent of its excess. -/
namespace UnbalancedGuardBudget

def price (e : ℕ) := (2 * e - 1) * e

theorem twiceSquare (e : ℕ) : price e + e = 2 * e ^ 2 := by
  cases e with
  | zero => rfl
  | succ e =>
    unfold price
    have : 2 * (e + 1) - 1 = 2 * e + 1 := by omega
    rw [this]
    ring

theorem forestPrice {k : ℕ} (w : Fin k → ℕ) :
    ∑ i, price (w i) ≤ price (∑ i, w i) := by
  unfold price
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
  have h : w i ≤ ∑ j, w j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  omega

theorem strictSquares {k e : ℕ} (w : Fin k → ℕ)
    (h : ∑ i, (w i)^2 < e^2) :
    ∑ i, price (w i) < price e := by
  by_cases hsum : e ≤ ∑ i, w i
  · have ht : ∑ i, price (w i) + ∑ i, w i = 2 * ∑ i, (w i)^2 := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => twiceSquare (w i)
    have := twiceSquare e
    omega
  · refine lt_of_le_of_lt (forestPrice w) ?_
    have : ∑ i, w i < e := by omega
    unfold price
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show
      2 * ∑ i, w i - 1 ≤ 2 * e - 1 by omega))
      (Nat.mul_lt_mul_of_pos_left this (by omega))

theorem halfDrop {k e : ℕ} (w : Fin k → ℕ) (pos : 0 < e)
    (total : ∑ i, w i ≤ 2 * e) (half : ∀ i, 2 * w i ≤ e) :
    ∑ i, price (w i) < price e := by
  have h : ∑ i, price (w i) ≤ (e-1)*(2*e) := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ total)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      Nat.mul_le_mul_right _ (by have := half i; omega)
  have ha := Nat.sub_add_cancel (show 1 ≤ e by omega)
  have hb := Nat.sub_add_cancel (show 1 ≤ 2*e by omega)
  unfold price at *
  nlinarith

/-- All children of both signs occur in one list. A partial unsuccessful
    build may stop at any frontier, with no assumption on the frontier rows. -/
inductive Work (L : ℕ) : ℕ → ℕ → ℕ → ℕ → Prop where
  | stop (e l : ℕ) : Work L e l 0 l
  | split (e l k : ℕ) (w r s c : Fin k → ℕ)
      (drop : ∑ i, price (w i) < price e)
      (size : ∑ i, r i ≤ 2 * L)
      (child : ∀ i, Work L (w i) (r i) (s i) (c i)) :
      Work L e l (1 + ∑ i, s i) (l + ∑ i, c i)

theorem account {L e l s c : ℕ} (tree : Work L e l s c) :
    s ≤ price e ∧ c ≤ l + 2*L*s := by
  induction tree with
  | stop => simp
  | split e l k w r s c drop size _ ih =>
    have hs : ∑ i, s i ≤ ∑ i, price (w i) :=
      Finset.sum_le_sum fun i _ => (ih i).1
    have hc : ∑ i, c i ≤ ∑ i, (r i + 2*L*s i) :=
      Finset.sum_le_sum fun i _ => (ih i).2
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
    rw [Nat.mul_add, Nat.mul_one]
    constructor <;> omega

theorem forestAccount {L k : ℕ} (w r s c : Fin k → ℕ)
    (size : ∑ i, r i ≤ L) (roots : ∀ i, Work L (w i) (r i) (s i) (c i)) :
    (∑ i, s i) ≤ price (∑ i, w i) ∧
    (∑ i, c i) ≤ L + 2*L*price (∑ i, w i) := by
  have h : ∑ i, s i ≤ price (∑ i, w i) :=
    le_trans (Finset.sum_le_sum fun i _ => (account (roots i)).1) (forestPrice w)
  have hc : ∑ i, c i ≤ ∑ i, (r i + 2*L*s i) :=
    Finset.sum_le_sum fun i _ => (account (roots i)).2
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hc
  exact ⟨h, hc.trans (Nat.add_le_add size (Nat.mul_le_mul_left _ h))⟩

theorem unbalanced {a k t : ℕ} (hk : 0 < k) (ha : 27*k ≤ a) (ht : t ≤ 2) :
    5*a + 16*k + t < 2*(3*a + 6*k) ∧
    2 * (price (3*a + 6*k) + 2 * price a) < price (5*a + 16*k + t) ∧
    2 * (3 * price a) < price (3*a + 6*k) := by
  have h1 := twiceSquare a
  have h2 := twiceSquare (3*a+6*k)
  have h3 := twiceSquare (5*a+16*k+t)
  have h4 : 1 ≤ k^2 := by nlinarith
  constructor
  · omega
  constructor <;> nlinarith [Nat.zero_le (a*k), Nat.zero_le (a*t), Nat.zero_le (k*t)]

end UnbalancedGuardBudget

#print axioms UnbalancedGuardBudget.strictSquares
#print axioms UnbalancedGuardBudget.halfDrop
#print axioms UnbalancedGuardBudget.forestAccount
#print axioms UnbalancedGuardBudget.unbalanced
