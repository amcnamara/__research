import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Weighted form of the independent-tuple count. The forbidden set is
the binary span of the current prefix in the application. -/
namespace FeedbackCell
open Finset

variable {D : Type*} [Fintype D] [DecidableEq D]

def paths (bad : List D → Finset D) (w : D → ℝ) :
    ℕ → List D → ℝ
  | 0, _ => 1
  | r+1, l => ∑ i ∈ univ \ bad l, w i * paths bad w r (i::l)

theorem plentiful (bad : List D → Finset D)
    (hb : ∀ l, (bad l).card ≤ 2^l.length)
    (w : D → ℝ) (hw : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ 1)
    (r : ℕ) (l : List D) (full : (2:ℝ)^(l.length+r) ≤ ∑ i, w i) :
    ((∑ i, w i)/2)^r ≤ paths bad w r l := by
  have tot := sum_nonneg (s:=univ) (fun i _ => hw i)
  induction r generalizing l with
  | zero => simp [paths]
  | succ r ih =>
    have loss : (∑ i ∈ bad l, w i) ≤ (2:ℝ)^l.length := by
      calc
        _ ≤ ∑ _ ∈ bad l, (1:ℝ) := sum_le_sum (fun i _ => cap i)
        _ = (bad l).card := by simp
        _ ≤ _ := by exact_mod_cast hb l
    have live : (∑ i, w i)/2 ≤ ∑ i ∈ univ \ bad l, w i := by
      have inc : (2:ℝ)^l.length ≤ 2^(l.length+r) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      have add := sum_sdiff (f := w) (subset_univ (bad l))
      rw [← Nat.add_assoc, pow_succ] at full
      linarith
    rw [paths, pow_succ']
    refine le_trans (mul_le_mul_of_nonneg_right live
      (pow_nonneg (div_nonneg tot (by norm_num)) r)) ?_
    rw [sum_mul]
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw i)
    apply ih
    simpa [Nat.add_assoc, Nat.add_comm 1 r] using full

#print axioms plentiful
end FeedbackCell
