import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
Count the joint support of an additive family of measurements,
after cancelling the measured rows on the independent neighboring changes.
-/

namespace ChoosingPrivateChangesOnTheOldLetters

open Finset
open scoped Classical
variable {I A B : Type} [Fintype I] [Fintype A] [AddCommGroup A] [AddCommGroup B]

theorem held {a v t : ℕ} (bound : 8*v ≤ 15*t + 8*a)
    (expansion : 0 < t → 39*t < 20*v) :
    t ≤ 14*a ∧ v ≤ 27*a := by omega

theorem contract {u v t r : ℕ} (fresh : 15*(t+r) < 8*v) (count : v = u+r) :
    15*t + 7*r < 8*u := by omega

theorem spaced {t v c w : ℕ} (positive : 0 < t)
    (expansion : 15*t < 8*v) (forest : t < 8 → v ≥ 2*t+1)
    (distance : c ≥ 2 → 50*c ≤ t) (count : v = c+w) : 7*t < 4*w := by
  by_cases h : c ≥ 2
  · have := distance h
    omega
  · by_cases ht : t < 8
    · have := forest ht
      omega
    · omega

theorem occupied (f : A →+ B) (w : A) (nw : f w ≠ 0) :
    Fintype.card A ≤ 2*(∑ a : A, if f a = 0 then 0 else 1 : ℕ) := by
  classical
  let g : A → ℕ := fun a => if f a = 0 then 0 else 1
  have move : (∑ a : A, g (a+w)) = ∑ a : A, g a := by
    apply sum_bij' (fun a _ => a+w) (fun a _ => a-w) <;> simp
  calc
    Fintype.card A = ∑ _ : A, (1 : ℕ) := by simp
    _ ≤ ∑ a : A, (g a + g (a+w)) := by
      apply sum_le_sum
      intro a _
      by_cases h : f a = 0
      · simp [g,h,nw]
      · simp [g,h]
    _ = 2*(∑ a : A, g a) := by rw [sum_add_distrib, move, two_mul]

theorem joint (f : I → A →+ B) (d : ℕ)
    (short : ∀ a, (∑ i, if f i a = 0 then 0 else 1 : ℕ) ≤ d) :
    (∑ i, if ∃ a, f i a ≠ 0 then 1 else 0 : ℕ) ≤ 2*d := by
  classical
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := A))
  rw [sum_mul]
  calc
    _ ≤ ∑ i, 2*(∑ a : A, if f i a = 0 then 0 else 1 : ℕ) := by
      apply sum_le_sum
      intro i _
      by_cases h : ∃ a, f i a ≠ 0
      · rw [if_pos h,one_mul]
        obtain ⟨a,ha⟩ := h
        exact occupied (f i) a ha
      · simp [h]
    _ = 2*(∑ a, ∑ i, if f i a = 0 then 0 else 1 : ℕ) := by
      rw [← mul_sum, sum_comm]
    _ ≤ 2*(∑ _ : A, d) := Nat.mul_le_mul_left _ (sum_le_sum fun a _ => short a)
    _ = 2*d* Fintype.card A := by simp [mul_comm,mul_left_comm,mul_assoc]

omit [Fintype A] in
/-- A line in a nontrivial character class can be normalized by any one
    representative. The correction for a change of representative is common
    to the whole class. -/
theorem normalize {K J : Type} [CommRing K] [AddCommGroup J]
    (tag : A →+ J) (s : A → K) (add : ∀ x y, s (x+y) = s x * s y)
    (r v b : A) (relabel : tag (r+b) = tag v)
    (p : I → A) (c : I → K) :
    tag (r+b-v) = 0 ∧
    ∑ i, c i * s (p i+b-v) = (∑ i, c i * s (p i-r)) * s (r+b-v) := by
  constructor
  · rw [map_sub,relabel,sub_self]
  · rw [sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_assoc,← add]
    have h : p i-r+(r+b-v) = p i+b-v := by
      rw [← add_sub_assoc,← add_assoc, sub_add_cancel]
    rw [h]

omit [AddCommGroup B] in
/-- Every nonconstant binary reading detects a neighboring pair. -/
theorem neighbor (f : ℕ → B) {m : ℕ}
    (diff : ∃ j, j ≤ m ∧ f j ≠ f 0) :
    ∃ i, i < m ∧ f (i+1) ≠ f i := by
  by_contra! h
  have constant : ∀ j, j ≤ m → f j = f 0 := by
    intro j
    induction j with
    | zero => intro; rfl
    | succ j ih =>
      intro hn
      exact (h j hn).trans (ih (Nat.le_of_succ_le hn))
  obtain ⟨j, hj, neq⟩ := diff
  exact neq (constant j hj)

#print axioms normalize
#print axioms neighbor
#print axioms held
#print axioms contract
#print axioms spaced
#print axioms joint
end ChoosingPrivateChangesOnTheOldLetters
