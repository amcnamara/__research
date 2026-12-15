import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CompactFusion.Count

open scoped Classical

variable {W M : Type*} [Fintype W] [Fintype M]

noncomputable def mass (w : W → ℝ) (E : W → Prop) : ℝ :=
  ∑ i, if E i then w i else 0

/-- A single mask and one of its two centres work before selecting a one-sided
test. The same event can therefore be used to condition all subsequent tests. -/
theorem common_conflict [Nonempty M]
    (w : W → ℝ) (nn : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    (bad loss : M → W → Prop) (conflict : M → Bool → W → Prop)
    (covers : ∀ j i, bad j i → loss j i ∨ conflict j false i ∨ conflict j true i)
    (density : ∀ i, (Fintype.card M : ℝ) / 512 ≤
        ∑ j, if bad j i then (1 : ℝ) else 0)
    (small : ∀ j, mass w (loss j) ≤ (1 : ℝ) / 1024) :
    ∃ j b, (1 : ℝ) / 2048 ≤ mass w (conflict j b) := by
  by_contra missed
  have upper (j : M) (b : Bool) : mass w (conflict j b) < (1 : ℝ) / 2048 :=
    lt_of_not_ge fun h => missed ⟨j,b,h⟩
  have ub (j : M) : mass w (bad j) < (1 : ℝ) / 512 := by
    have le : mass w (bad j) ≤ mass w (loss j) +
        mass w (conflict j false) + mass w (conflict j true) := by
      unfold mass
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      have h := nn i
      have hit := covers j i
      split_ifs <;> first | linarith | tauto
    linarith [small j, upper j false, upper j true]
  have lt : ∑ j, mass w (bad j) < ∑ _j : M, (1 : ℝ) / 512 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ => ub j
  have lower : (Fintype.card M : ℝ) / 512 ≤ ∑ j, mass w (bad j) := by
    unfold mass
    rw [Finset.sum_comm]
    calc
      _ = ∑ i, w i * ((Fintype.card M : ℝ) / 512) := by
        rw [← Finset.sum_mul, total, one_mul]
      _ ≤ ∑ i, ∑ j, if bad j i then w i else 0 := by
        apply Finset.sum_le_sum
        intro i _
        have h := mul_le_mul_of_nonneg_left (density i) (nn i)
        rw [Finset.mul_sum] at h
        simpa only [mul_ite, mul_one, mul_zero] using h
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lt
  linarith

/-- Truncate at sixteen times the predicted number of good bins. Weights
here already include the indicator that the marked point is in a good bin.
On that event there are m positive choices, and d are sampled without
replacement, or all choices when m is smaller. -/
theorem marked_selection (w m : W → ℝ) (u K d : ℝ)
    (nn : ∀ i, 0 ≤ w i) (pos : ∀ i, w i ≠ 0 → 0 < m i)
    (hd : 0 < d) (le : d ≤ K)
    (lower : u / 2 ≤ ∑ i, w i)
    (upper : ∑ i, w i * m i ≤ 4 * u * K) :
    u * d / (64 * K) ≤ ∑ i, w i * min 1 (d / m i) := by
  have kp : 0 < K := lt_of_lt_of_le hd le
  let keep (i : W) := if m i ≤ 16 * K then w i else 0
  have trunc : 16 * K * ((∑ i, w i) - ∑ i, keep i) ≤ 4 * u * K := by
    apply le_trans _ upper
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have pw := nn i
    by_cases z : w i = 0
    · simp [z,keep]
    have pm := pos i z
    unfold keep
    split <;> nlinarith
  have kept : u / 4 ≤ ∑ i, keep i := by
    apply le_of_mul_le_mul_right _ kp
    nlinarith
  calc
    _ = u / 4 * (d / (16 * K)) := by ring
    _ ≤ (∑ i, keep i) * (d / (16 * K)) :=
      mul_le_mul_of_nonneg_right kept (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro i _
      have pw := nn i
      by_cases z : w i = 0
      · simp [z,keep]
      have pm := pos i z
      unfold keep
      split
      · rename_i kept_i
        apply mul_le_mul_of_nonneg_left _ pw
        exact le_min ((div_le_one (by positivity)).mpr (by linarith))
          (div_le_div_of_nonneg_left hd.le pm kept_i)
      · rw [zero_mul]
        exact mul_nonneg pw (le_min zero_le_one (by positivity))

#print axioms common_conflict
#print axioms marked_selection

end CompactFusion.Count
