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

/-!
One common dictionary for ALL the descriptions. After guessing n new
addresses one may use their whole set as the next initial dictionary.
In particular the addresses recorded while the reference was frozen
are available at the next round. No descriptor parameters are fixed
across rounds.
-/
namespace HiddenClockKeys.Probe
open Finset
variable {X : Type} [DecidableEq X] [Fintype X]

/-- A bound at every leaf, with a common nonnegative weight c, propagates
to the root. Only sets of the terminal size are needed. -/
theorem leaf_bound (p : Probe X) (T : Finset (Finset X)) (K : ℕ) (B c : ℝ)
    (hb : 0 ≤ B) (terminal : ∀ s : Finset X, s.card = K →
      ((T.filter (s ⊆ ·)).card : ℝ) * c ≤ B)
    (n : ℕ) (d s : Finset X) (size : s.card + n = K) :
    (∑ g ∈ T, p.win g n d s) * c ≤ B := by
  induction n generalizing d s with
  | zero =>
    simpa only [win, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      using terminal s (by simpa using size)
  | succ n ih =>
    simp only [win]
    rw [sum_comm, sum_mul]
    calc
      _ ≤ ∑ x ∈ univ \ s, p.w d x * B := by
        refine sum_le_sum ?_
        intro x hx
        rw [← mul_sum, sum_add_distrib, mul_assoc, add_mul]
        have eq : (insert x s).card + n = K := by
          rw [card_insert_of_not_mem (mem_sdiff.mp hx).2]
          omega
        calc
          _ ≤ p.w d x / 2 * (B + B) :=
            mul_le_mul_of_nonneg_left (add_le_add (ih _ _ eq) (ih _ _ eq))
              (div_nonneg (p.pos d x) (by norm_num))
          _ = p.w d x * B := by ring
      _ ≤ B := by
        rw [← sum_mul]
        have le : ∑ x ∈ univ \ s, p.w d x ≤ 1 :=
          (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => p.pos d _)).trans
            (p.mass d)
        exact mul_le_of_le_one_left hb le

/-- If no small dictionary suffices simultaneously for all descriptions
on any table in T, an entire sequence of L choices must be paid for. -/
theorem missing_dictionary {J : Type} (menu : Finset J) (P : J → Probe X)
    (T : Finset (Finset X)) (r L : ℕ) (hr : 0 < r) (τ B : ℝ)
    (ht : 0 ≤ τ) (hb : 0 ≤ B)
    (terminal : ∀ s : Finset X, s.card = L * r →
      ((T.filter (s ⊆ ·)).card : ℝ) ≤ B)
    (miss : ∀ g ∈ T, ∀ d : Finset X, d ⊆ g → d.card < L * r →
      ∃ j ∈ menu, (P j).Bad g τ r d) :
    (T.card : ℝ) * (τ / 2) ^ (L * r) ≤ B * (menu.card : ℝ) ^ L := by
  let w := (τ/2)^r
  have hw : 0 ≤ w := by unfold w; positivity
  have step (i : ℕ) (d : Finset X) (size : d.card + i * r = L * r) :
      ((T.filter (d ⊆ ·)).card : ℝ) * w ^ i ≤ B * (menu.card : ℝ) ^ i := by
    induction i generalizing d with
    | zero =>
      simpa using terminal d (by simpa using size)
    | succ i ih =>
      rw [Nat.succ_mul] at size
      have lt : d.card < L * r := by omega
      have total : ((T.filter (d ⊆ ·)).card : ℝ) * w ≤
          ∑ g ∈ T, ∑ j ∈ menu, (P j).win g r d d := by
        rw [← nsmul_eq_mul, ← sum_const]
        calc
          _ ≤ ∑ g ∈ T.filter (d ⊆ ·), ∑ j ∈ menu, (P j).win g r d d := by
            apply sum_le_sum
            intro g hg
            obtain ⟨inT,sub⟩ := mem_filter.mp hg
            obtain ⟨j,hj,bad⟩ := miss g inT d sub lt
            exact ((P j).heavy g r d τ ht sub bad).trans
              (single_le_sum (f := fun k => (P k).win g r d d)
                (fun k _ => (P k).nonneg _ _ _ _) hj)
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun g _ _ => sum_nonneg fun j _ => (P j).nonneg g r d d)
      rw [pow_succ', ← mul_assoc]
      refine (mul_le_mul_of_nonneg_right total (pow_nonneg hw i)).trans ?_
      rw [sum_comm, sum_mul]
      calc
        _ ≤ ∑ _ ∈ menu, B * (menu.card : ℝ) ^ i := by
          refine sum_le_sum ?_
          intro j _
          apply (P j).leaf_bound T (d.card+r) _ _ (by positivity) _ r d d rfl
          intro s hs
          exact ih s (by omega)
        _ = _ := by rw [sum_const, nsmul_eq_mul, pow_succ]; ring
  simpa [w, pow_mul'] using
    step L ∅ (by simp)

end HiddenClockKeys.Probe

#print axioms HiddenClockKeys.Probe.missing_dictionary
