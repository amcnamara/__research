import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Finite estimate for a table of hidden keys. A reference distribution can
depend arbitrarily on guessed earlier keys. The sampling tree advances
the guessed set on every edge. An independent coin chooses whether to
change the reference set. Only at a leaf do we check the actual table.
-/
namespace HiddenClockKeys

open Finset
variable {X : Type} [DecidableEq X] [Fintype X]

structure Probe (X : Type) [DecidableEq X] [Fintype X] where
  w : Finset X → X → ℝ
  pos : ∀ d x, 0 ≤ w d x
  mass : ∀ d, (∑ x, w d x) ≤ 1

namespace Probe
variable (p : Probe X)

/-- Guess n additional keys. The initial guessed set is s and the
reference dictionary is d. The test of containment is at the leaves. -/
noncomputable def win (g : Finset X) : ℕ → Finset X → Finset X → ℝ
  | 0, _, s => if s ⊆ g then 1 else 0
  | n+1, d, s => ∑ x ∈ univ \ s, p.w d x / 2 *
      (win g n (insert x d) (insert x s) + win g n d (insert x s))

theorem nonneg (g : Finset X) (n : ℕ) (d s : Finset X) : 0 ≤ p.win g n d s := by
  induction n generalizing d s with
  | zero => simp only [win]; split <;> norm_num
  | succ n ih =>
    rw [win]
    exact sum_nonneg fun x _ => mul_nonneg (div_nonneg (p.pos d x) (by norm_num))
      (add_nonneg (ih _ _) (ih _ _))

theorem total_bound (T : Finset (Finset X)) (ρ : ℝ) (hr : 0 ≤ ρ)
    (small : ∀ s : Finset X, ((T.filter (s ⊆ ·)).card : ℝ) ≤ T.card * ρ ^ s.card)
    (n : ℕ) (d s : Finset X) :
    ∑ g ∈ T, p.win g n d s ≤ T.card * ρ ^ (s.card + n) := by
  induction n generalizing d s with
  | zero =>
    simpa only [win, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, Nat.add_zero]
      using small s
  | succ n ih =>
    simp only [win]
    rw [sum_comm]
    let B := (T.card : ℝ) * ρ ^ (s.card + (n+1))
    calc
      _ ≤ ∑ x ∈ univ \ s, p.w d x * B := by
        refine sum_le_sum ?_
        intro x hx
        have hs := (mem_sdiff.mp hx).2
        rw [← mul_sum, sum_add_distrib]
        have eq : (insert x s).card + n = s.card + (n+1) := by
          rw [card_insert_of_not_mem hs]
          omega
        have up : ∀ u, ∑ g ∈ T, p.win g n u (insert x s) ≤ B := by
          intro u
          simpa only [B,eq] using ih u (insert x s)
        calc
          _ ≤ p.w d x / 2 * (B + B) :=
            mul_le_mul_of_nonneg_left (add_le_add (up _) (up _))
              (div_nonneg (p.pos d x) (by norm_num))
          _ = p.w d x * B := by ring
      _ ≤ B := by
        rw [← sum_mul]
        have le : ∑ x ∈ univ \ s, p.w d x ≤ 1 :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => p.pos d _)).trans
            (p.mass d)
        exact mul_le_of_le_one_left (by unfold B; positivity) le

/-- If all remaining marks are light but there are enough of them,
keeping d fixed throughout finds n further keys with the displayed mass. -/
theorem light (g : Finset X) (n : ℕ) (d s : Finset X) (τ : ℝ) (ht : 0 ≤ τ)
    (sub : s ⊆ g) (few : ∀ x ∈ g \ s, p.w d x ≤ τ)
    (large : n * τ ≤ ∑ x ∈ g \ s, p.w d x) :
    (τ / 2)^n ≤ p.win g n d s := by
  induction n generalizing s with
  | zero => simp [win,sub]
  | succ n ih =>
    rw [win, pow_succ]
    have base : 0 ≤ (τ/2)^n := by positivity
    calc
      _ ≤ (τ/2)^n * ((∑ x ∈ g \ s, p.w d x) / 2) := by
        have ht' : τ ≤ ∑ x ∈ g \ s, p.w d x := by
          apply le_trans _ large
          have : 0 ≤ (n:ℝ) * τ := by positivity
          push_cast
          linarith
        exact mul_le_mul_of_nonneg_left (by linarith) base
      _ = ∑ x ∈ g \ s, p.w d x / 2 * (τ/2)^n := by
        rw [← sum_mul, mul_comm]
        simp only [div_eq_mul_inv, sum_mul]
      _ ≤ ∑ x ∈ g \ s, p.w d x / 2 *
          (p.win g n (insert x d) (insert x s) + p.win g n d (insert x s)) := by
        apply sum_le_sum
        intro x hx
        have next := ih (insert x s) (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,sub⟩)
        rw [sdiff_insert] at next
        have val := next (fun y hy => few y (mem_of_mem_erase hy))
        have eq := sum_erase_add (g \ s) (p.w d) hx
        have h := few x hx
        push_cast at large
        exact mul_le_mul_of_nonneg_left ((val (by linarith)).trans
          (le_add_of_nonneg_left (p.nonneg _ _ _ _))) (div_nonneg (p.pos d x) (by norm_num))
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro x hx
          exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩
        · intro x _ _
          exact mul_nonneg (div_nonneg (p.pos d x) (by norm_num))
            (add_nonneg (p.nonneg _ _ _ _) (p.nonneg _ _ _ _))

/-- A run that can continue for all n steps or reach a light remainder
with mass at least the remaining budget times the threshold. -/
def Bad (g : Finset X) (τ : ℝ) : ℕ → Finset X → Prop
  | 0, _ => True
  | n+1, d =>
      ((∀ x ∈ g \ d, p.w d x ≤ τ) ∧ (n+1:ℕ) * τ ≤ ∑ x ∈ g \ d, p.w d x) ∨
      (∃ x ∈ g \ d, τ ≤ p.w d x ∧ Bad g τ n (insert x d))

theorem heavy (g : Finset X) (n : ℕ) (d : Finset X) (τ : ℝ) (ht : 0 ≤ τ)
    (sub : d ⊆ g) (bad : p.Bad g τ n d) :
    (τ/2)^n ≤ p.win g n d d := by
  induction n generalizing d with
  | zero => simp [win,sub]
  | succ n ih =>
    rw [Bad] at bad
    rcases bad with ⟨few,large⟩ | ⟨x,hx,hw,h⟩
    · exact p.light g (n+1) d d τ ht sub few large
    · have next := ih (insert x d) (insert_subset_iff.mpr ⟨(mem_sdiff.mp hx).1,sub⟩) h
      rw [win,pow_succ,mul_comm]
      apply le_trans _ (single_le_sum (a:=x) _ (mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩))
      · exact mul_le_mul (by linarith)
          (next.trans (le_add_of_nonneg_right (p.nonneg _ _ _ _)))
          (by positivity) (div_nonneg (p.pos d x) (by norm_num))
      · intro y _
        exact mul_nonneg (div_nonneg (p.pos d y) (by norm_num))
          (add_nonneg (p.nonneg _ _ _ _) (p.nonneg _ _ _ _))

/-- Count all bad tables for a fixed reference rule, without treating
adaptively exposed bits as independent. -/
theorem count_bad (T : Finset (Finset X)) (ρ τ : ℝ) (hr : 0 ≤ ρ) (ht : 0 ≤ τ)
    (small : ∀ s : Finset X, ((T.filter (s ⊆ ·)).card : ℝ) ≤ T.card * ρ ^ s.card)
    (n : ℕ) (U : Finset (Finset X)) (sub : U ⊆ T)
    (bad : ∀ g ∈ U, p.Bad g τ n ∅) :
    (U.card:ℝ) * (τ / 2)^n ≤ T.card * ρ^n := by
  calc
    _ = ∑ _g ∈ U, (τ / 2)^n := by simp
    _ ≤ ∑ g ∈ U, p.win g n ∅ ∅ :=
      sum_le_sum fun g hg => p.heavy g n ∅ τ ht (empty_subset _) (bad g hg)
    _ ≤ ∑ g ∈ T, p.win g n ∅ ∅ :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => p.nonneg _ _ _ _
    _ ≤ _ := by simpa using p.total_bound T ρ hr small n ∅ ∅

end Probe
end HiddenClockKeys

#print axioms HiddenClockKeys.Probe.count_bad
