import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
Pair the secrets by their required first bit. The simulator for each
presentation may have its own negative-path bit and addressed set.
Count the total separations of pairs by just one public bit reader.
-/
namespace PublicOrderExposure

open Finset
variable {I J : Type*} (U : Finset I) (S : Finset J)
variable (f : I → Bool → J → Bool) (b : J → Bool) (hit : J → Finset (Bool × I))

theorem separated (j : J)
    (correct : ∀ i ∈ U, ∀ a, (a, i) ∉ hit j → f i a j = b j) :
    (U.filter fun i => f i false j ≠ f i true j).card ≤ (hit j).card := by
  apply card_le_card_of_injOn (fun i => (decide (f i false j = b j), i))
  · intro i hi
    obtain ⟨mem, ne⟩ := mem_filter.mp hi
    by_cases h : f i false j = b j
    · simp only [h, decide_true]
      by_contra bad
      exact ne (h.trans (correct i mem true bad).symm)
    · simp only [h, decide_false]
      by_contra bad
      exact h (correct i mem false bad)
  · intro i _ k _ eq
    exact congrArg Prod.snd eq

theorem total
    (correct : ∀ j ∈ S, ∀ i ∈ U, ∀ a, (a, i) ∉ hit j → f i a j = b j) :
    (∑ i ∈ U, (S.filter fun j => f i false j ≠ f i true j).card)
      ≤ ∑ j ∈ S, (hit j).card := by
  calc
    _ = ∑ i ∈ U, ∑ j ∈ S, if f i false j ≠ f i true j then 1 else 0 := by
      simp only [card_filter]
    _ = ∑ j ∈ S, ∑ i ∈ U, if f i false j ≠ f i true j then 1 else 0 := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      simpa only [card_filter] using separated U f b hit j (correct j hj)

theorem budget (R Q : ℕ)
    (correct : ∀ j ∈ S, ∀ i ∈ U, ∀ a, (a, i) ∉ hit j → f i a j = b j)
    (diff : ∀ i ∈ U, R ≤ (S.filter fun j => f i false j ≠ f i true j).card)
    (cap : ∀ j ∈ S, (hit j).card ≤ Q) :
    U.card * R ≤ S.card * Q := by
  have h := (sum_le_sum diff).trans ((total U S f b hit correct).trans (sum_le_sum cap))
  simpa using h

/-- The zero list has g weights g. On the other list the first g-1
    weights are g+1 and the last is 1. The bit t is the last reply. -/
theorem balanced (g x y t : ℤ) (pos : 0 < g)
    (ht : 0 ≤ t) (inc : t ≤ y) (ex : y ≤ g - 1 + t) (bit : t ≤ 1)
    (h : g*x + (g+1)*y = g*g + g*t) :
    (x = g ∧ y = 0) ∨ (x = 0 ∧ y = g) := by
  have lo : 0 ≤ y := by omega
  have hi : y ≤ g := by omega
  have eq : y = g * (g + t - x - y) := by linarith
  have a : 0 ≤ g + t - x - y := by
    by_contra! hneg
    have z := mul_neg_of_pos_of_neg pos hneg
    linarith only [eq, lo, z]
  have b : g + t - x - y ≤ 1 := by
    by_contra! hbig
    have z := mul_lt_mul_of_pos_left hbig pos
    linarith only [eq, hi, z]
  rcases (by omega : g + t - x - y = 0 ∨ g + t - x - y = 1) with u | u
  · rw [u, mul_zero] at eq
    omega
  · rw [u, mul_one] at eq
    omega

#print axioms balanced
#print axioms separated
#print axioms total
#print axioms budget
end PublicOrderExposure
