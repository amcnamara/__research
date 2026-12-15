import Mathlib

/-! Count distinct inspected inputs, granting an arbitrary last guess.
Queries can be bypassed, repeated labels only spend once. -/
namespace ForwardWorkVisitBudget
open Finset

variable {ι : Type*} [DecidableEq ι] {E : Type*}

/-- One expanded query path. Each slot has a chosen active label or a
bypass and two evaluation maps for the marked and empty runs. -/
structure Slot (ι E : Type*) where
  label : Option ι
  marked : E → E
  empty : E → E

def visits : List (Slot ι E) → Finset ι
  | [] => ∅
  | s :: p => s.label.toFinset ∪ visits p

theorem number (p : List (Slot ι E)) : (visits p).card ≤ p.length := by
  induction p with
  | nil => simp [visits]
  | cons h t ih =>
    have small : h.label.toFinset.card ≤ 1 := by cases h.label <;> simp
    rw [visits, List.length_cons]
    exact (card_union_le _ _).trans (by omega)

theorem untouched (p : List (Slot ι E)) (j : ι)
    (agree : ∀ s ∈ p, s.label ≠ some j → s.marked = s.empty)
    (missing : j ∉ visits p) (initial : E) :
    p.foldl (fun x s => s.marked x) initial =
    p.foldl (fun x s => s.empty x) initial := by
  induction p generalizing initial with
  | nil => rfl
  | cons h t ih =>
    rw [visits, mem_union, not_or] at missing
    have absent : h.label ≠ some j := by
      intro e
      apply missing.1
      simp [e]
    rw [List.foldl_cons, List.foldl_cons, agree h (by simp) absent]
    exact ih (fun s hs => agree s (by simp [hs])) missing.2 _

variable [Fintype ι] {α : Type*} [Fintype α]

/-- In one empty-oracle outcome, either an inspected label or the single
guess can pay for success. The error is allowed for approximation by a
recording contraction. -/
theorem budget (Q : ℕ) (seen : α → Finset ι) (guess : α → ι)
    (mass : α → ℝ) (success : ι → ℝ) (err : ℝ)
    (paid : ∀ a, (seen a).card ≤ Q) (positive : ∀ a, 0 ≤ mass a)
    (norm : ∑ a, mass a ≤ 1)
    (events : ∀ j, success j ≤
      (∑ a, if j ∈ insert (guess a) (seen a) then mass a else 0) + err) :
    ∑ j, success j ≤ (Q:ℝ) + 1 + Fintype.card ι * err := by
  have localCharge (a : α) :
      (∑ j, if j ∈ insert (guess a) (seen a) then mass a else 0) ≤
        ((Q:ℝ)+1)*mass a := by
    have c : (insert (guess a) (seen a)).card ≤ Q + 1 :=
      (card_insert_le _ _).trans (Nat.add_le_add_right (paid a) 1)
    rw [← sum_filter, show univ.filter (fun j => j ∈ insert (guess a) (seen a)) = insert (guess a) (seen a) by ext; simp, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (positive a)
  apply (sum_le_sum (fun j (_ : j ∈ (univ : Finset ι)) => events j)).trans
  rw [sum_add_distrib, sum_comm, sum_const, card_univ, nsmul_eq_mul]
  apply add_le_add_right
  have k := sum_le_sum (fun a (_ : a ∈ (univ : Finset α)) => localCharge a)
  rw [← mul_sum] at k
  exact k.trans (mul_le_of_le_one_right (by positivity) norm)

/-- Use the common no-visit sector to pass from unit vectors to
the previous counting inequality. -/
theorem compare (hit keep guess err : ℝ)
    (upper : hit + keep ≤ 1 + err)
    (failure : 1 ≤ keep + guess) : hit ≤ guess + err := by
  linarith


/-- f k is the remaining unvisited probability after k forward
slots. The last slot can be a guess. This also covers the case
when the answer is the preimage of a public label. -/
theorem unseen (f : ℕ → ℝ) (D : ℝ) (T : ℕ)
    (large : (T:ℝ) ≤ D)
    (start : f 0 = 1)
    (step : ∀ i < T, (D-i-1)*f i ≤ (D-i)*f (i+1)) :
    D-T ≤ D*f T := by
  induction T with
  | zero => simp [start]
  | succ k ih =>
    push_cast at large ⊢
    have hd : 0 ≤ D := by linarith [show (0:ℝ) ≤ k by positivity]
    have h1 := ih (by linarith) (fun i hi => step i (by omega))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ D-k-1 by linarith)
    have h3 := mul_le_mul_of_nonneg_left (step k (by omega)) hd
    apply le_of_mul_le_mul_left _ (show 0 < D - k by linarith)
    linarith only [h2,h3]

theorem finalGuess (f : ℕ → ℝ) (D : ℝ) (Q : ℕ)
    (large : (Q:ℝ)+1 ≤ D) (start : f 0 = 1)
    (step : ∀ i < Q + 1, (D-i-1)*f i ≤ (D-i)*f (i+1))
    (hit : ℝ) (failure : hit + f (Q+1) ≤ 1) :
    D * hit ≤ Q + 1 := by
  have h := unseen f D (Q+1) (by push_cast; exact large) start step
  push_cast at h
  have hd : 0 ≤ D := by linarith [show (0:ℝ) ≤ Q by positivity]
  linarith only [h, mul_le_mul_of_nonneg_left failure hd]

#print axioms unseen
#print axioms finalGuess
#print axioms number
#print axioms untouched
#print axioms budget
#print axioms compare
end ForwardWorkVisitBudget
