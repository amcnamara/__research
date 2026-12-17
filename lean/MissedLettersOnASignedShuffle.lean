import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
namespace MissedLettersOnASignedShuffle

/-- Each test in a fixed state segment may inspect its input adaptively. -/
inductive Tree (I A B : Type) where
  | done (b : B)
  | read (i : I) (child : A → Tree I A B)

variable {I A B : Type}

def run (w : I → A) : Tree I A B → List I × B
  | .done b => ([], b)
  | .read i t => let r := run w (t (w i)); (i :: r.1, r.2)

/-- No unqueried letter affects the test, including the exact list
of slots needed for the sample and first missed positions. -/
theorem unchanged (x y : I → A) (t : Tree I A B)
    (h : ∀ i ∈ (run x t).1, x i = y i) : run x t = run y t := by
  induction t with
  | done => rfl
  | read i t ih =>
    have hi : x i = y i := h i (by simp [run])
    have hs := ih (x i) (fun j hj => h j (by simp [run, hj]))
    simp only [run, ← hi, hs]

theorem survivor {J : Type} [Fintype I] [Fintype J] [DecidableEq A]
    (E : I → J → Prop) (k : ℕ)
    (hit : ∀ s : Finset I, ∀ t : Finset J, k ≤ s.card → k ≤ t.card →
        ∃ i ∈ s, ∃ j ∈ t, E i j)
    (x x' : I → A) (y y' : J → A)
    (ok : ∀ i j, E i j → x i = x' i ∨ y j = y' j) :
    #{i | x i ≠ x' i} < k ∨ #{j | y j ≠ y' j} < k := by
  by_contra! h
  obtain ⟨i,hi,j,hj,edge⟩ := hit _ _ h.1 h.2
  exact (ok i j edge).elim (mem_filter.mp hi).2 (mem_filter.mp hj).2

/-- Keep the whole sign table fixed when optimizing both legs.
No independence of their responses from the table is assumed. -/
theorem fourth {J : Type} [Fintype I] [Fintype J]
    (R : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) :
    (∑ y, v y * ∑ i, u i * R i y)^4 ≤
    (∑ y, v y ^ 2)^2 * (∑ i, u i ^ 2)^2 *
    ∑ i, ∑ j, (∑ y, R i y * R j y)^2 := by
  let H (y : J) := ∑ i, u i * R i y
  let G (i j : I) := ∑ y, R i y * R j y
  let b (i : I) := ∑ j, u j * G i j
  let U := ∑ i, u i ^ 2
  let V := ∑ y, v y ^ 2
  have hu : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have id : (∑ y, H y ^ 2) = ∑ i, u i * b i := by
    simp only [H, b, G, pow_two, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun y _ => by ring
  have bb : (∑ i, b i ^ 2) ≤ U * ∑ i, ∑ j, (G i j) ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => sum_mul_sq_le_sq_mul_sq univ u (G i))
  have hh : (∑ y, H y ^ 2)^2 ≤ U^2 * ∑ i, ∑ j, (G i j)^2 := by
    rw [id, pow_two U, mul_assoc]
    exact (sum_mul_sq_le_sq_mul_sq univ u b).trans (mul_le_mul_of_nonneg_left bb hu)
  have c := sum_mul_sq_le_sq_mul_sq univ v H
  change (∑ y, v y * H y)^4 ≤ V^2 * U^2 * ∑ i, ∑ j, (G i j)^2
  rw [show 4 = 2 * 2 by rfl, pow_mul, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (sq_nonneg V))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (sq_nonneg _) c 2

#print axioms unchanged
#print axioms survivor
#print axioms fourth
end MissedLettersOnASignedShuffle
