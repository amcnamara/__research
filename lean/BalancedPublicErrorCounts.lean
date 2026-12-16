import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The label prefixes available at one erasure have completion counts.
Each reader can be given every preceding true bit. Its current answer
cannot depend on the true value of the present bit. This makes the map
from proposed labels to proposed error words a permutation. The argument
does not need independence of the replies, or any feedback in the search. -/

namespace BalancedPublicErrorCounts
open Finset

variable {k : ℕ} {I : Type}
abbrev Block (k : ℕ) := Fin k → Bool

def causal (predict : Block k → Block k) : Prop :=
  ∀ x y j, (∀ h, h < j → x h = y h) → predict x j = predict y j

def errors (predict : Block k → Block k) (x : Block k) : Block k :=
  fun j => x j != predict x j

theorem permutes {predict : Block k → Block k} (h : causal predict) :
    Function.Bijective (errors predict) := by
  suffices e : Function.Injective (errors predict) from
    ⟨e, Finite.injective_iff_surjective.mp e⟩
  intro x y eq
  funext j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have bit := congrFun eq j
    simp only [errors, h x y j ih] at bit
    revert bit
    cases predict y j <;> cases x j <;> cases y j <;> decide

/-- The strict inequality needs to hold on only one actual candidate.
An index with zero good completions cannot be the chosen one. -/
theorem chooseDeletion (R : Finset I) (predict : I → Block k → Block k)
    (bad : I → Block k → ℕ) (good : Block k → ℕ)
    (delay : ∀ i ∈ R, causal (predict i))
    (h : (∑ i ∈ R, ∑ y, bad i y) < ∑ y, good y) :
    ∃ z, 0 < good z ∧ (∑ i ∈ R, bad i (errors (predict i) z)) < good z := by
  by_contra! fail
  apply (not_le_of_gt h)
  have bound (y : Block k) : good y ≤ ∑ i ∈ R, bad i (errors (predict i) y) := by
    by_cases pos : 0 < good y
    · exact fail y pos
    omega
  refine le_trans (sum_le_sum (s := univ) fun y _ => bound y) ?_
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun i hi =>
    Equiv.sum_comp (Equiv.ofBijective _ (permutes (delay i hi))) (bad i))

theorem final {R : Finset I} {bad : I → ℕ} (h : (∑ i ∈ R, bad i) < 1) :
    ∀ i ∈ R, bad i = 0 := by
  intro i hi
  have r : bad i ≤ ∑ j ∈ R, bad j := single_le_sum (fun _ _ => Nat.zero_le _) hi
  omega

/-- There are T labels of each kind. Exactly a and b of their replies,
respectively, are one. Thus equality of two opposite replies is common
whenever their counts are close. -/
theorem conflicts (T a b d : ℤ) (e : (a-b)^2 < d) :
    T^2 < 2*(a*b + (T-a)*(T-b)) + d := by
  nlinarith [sq_nonneg (a+b-T)]

/-- For the old weighted balance table, the last positive-class slot has
reply bit r. This lower bounds twice the absolute deviation in addresses. -/
theorem deviation (T a b r : ℤ) (ht : 0 ≤ T) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    T ≤ 2 * |T*a + (T+1)*b - T*r - T^2| + |a-b| := by
  let z := a+b-T-r
  have same : T*a + (T+1)*b - T*r - T^2 = T*z+b := by dsimp [z]; ring
  rw [same]
  have lo := le_abs_self (a-b)
  have hi := neg_le_abs (a-b)
  by_cases pos : 0 ≤ z
  · have prod := mul_nonneg ht pos
    have large : T ≤ a+b := by dsimp [z] at pos; omega
    linarith [le_abs_self (T*z+b)]
  · have neg : z ≤ -1 := by omega
    have prod := mul_le_mul_of_nonneg_left neg ht
    have small : a+b ≤ T := by dsimp [z] at neg; omega
    linarith [neg_le_abs (T*z+b)]

#print axioms permutes
#print axioms chooseDeletion
#print axioms final
#print axioms conflicts
#print axioms deviation

end BalancedPublicErrorCounts
