import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SupportedProofs

open scoped Classical

variable {I Y : Type*} [Fintype I] [Fintype Y]

noncomputable def used (w : Y → ℝ) (W : Y → Prop) :=
  ∑ y, if W y then w y else 0

noncomputable def hits (hit : Y → I → Prop) (y : Y) :=
  ∑ i, if hit y i then (1 : ℝ) else 0

/-- Give every mandatory indicator weight at least one from genuine negative
inputs. An input with a valid decoded assignment can support at most one
block of indicators. Any other input can support at most 1/(2A) of a block. -/
theorem count {b L A : ℝ} {w : Y → ℝ} {W : Y → Prop} {hit : Y → I → Prop}
    (size : (Fintype.card I : ℝ) = b * L)
    (scale : 1 ≤ A) (length : 0 < L) (nn : ∀ y, 0 ≤ w y)
    (joint : ∀ i, 1 ≤ ∑ y, if hit y i then w y else 0)
    (any : ∀ y, hits hit y ≤ L)
    (wrong : ∀ y, ¬ W y → 2 * A * hits hit y ≤ L) :
    2 * A * b ≤ (2 * A - 1) * used w W + ∑ y, w y := by
  have cover : b * L ≤ ∑ y, hits hit y * w y := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => joint i)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, size] at h
    rw [Finset.sum_comm] at h
    simpa only [hits, Finset.sum_mul, ite_mul, one_mul, zero_mul] using h
  have ap : 0 ≤ 2 * A := by linarith
  have atRow (y : Y) :
      2 * A * (hits hit y * w y) ≤
      ((2 * A - 1) * (if W y then w y else 0) + w y) * L := by
    by_cases u : W y
    · rw [if_pos u]
      have z := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (any y) (nn y)) ap
      linarith
    · rw [if_neg u]
      have z := mul_le_mul_of_nonneg_right (wrong y u) (nn y)
      linarith
  apply le_of_mul_le_mul_right _ length
  calc
    _ = 2 * A * (b * L) := by ring
    _ ≤ 2 * A * (∑ y, hits hit y * w y) := mul_le_mul_of_nonneg_left cover ap
    _ = ∑ y, 2 * A * (hits hit y * w y) := Finset.mul_sum _ _ _
    _ ≤ _ := Finset.sum_le_sum (fun y _ => atRow y)
    _ = _ := by rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, used]

/-- A tight list or fractional cover uses only inputs giving the witness.
Here g is the mass of the validating rows and w the total mass. -/
theorem tight {A b g w : ℝ} (scale : 1 ≤ A)
    (counted : 2 * A * b ≤ (2 * A - 1) * g + w)
    (sub : g ≤ w) (cap : w ≤ b) : g = b ∧ w = b := by
  have pos : 0 < 2 * A - 1 := by linarith
  have bg : b ≤ g := by
    apply le_of_mul_le_mul_left _ pos
    linarith
  exact ⟨le_antisymm (sub.trans cap) bg, le_antisymm cap (bg.trans sub)⟩

theorem read_word {b L A : ℝ} {w : Y → ℝ} {W : Y → Prop} {hit : Y → I → Prop}
    (size : (Fintype.card I : ℝ) = b * L)
    (scale : 1 ≤ A) (positive : 0 < b) (length : 0 < L)
    (budget : ∑ y, w y ≤ b * A) (nn : ∀ y, 0 ≤ w y)
    (joint : ∀ i, 1 ≤ ∑ y, if hit y i then w y else 0)
    (any : ∀ y, hits hit y ≤ L)
    (wrong : ∀ y, ¬ W y → 2 * A * hits hit y ≤ L) :
    ∃ y, 0 < w y ∧ W y := by
  have h := count size scale length nn joint any wrong
  by_contra nil
  have u : used w W = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    split
    · exact le_antisymm (le_of_not_gt (fun z => nil ⟨y, z, by assumption⟩)) (nn y)
    · rfl
  rw [u] at h
  have z := mul_pos (show 0 < A by linarith) positive
  linarith

omit [Fintype Y] in
/-- Collision outside the intended input is charged only on the actual
decoded word. When that word is x, every match must lie in the activated
group and the assignment check is required. -/
theorem row_bounds {X J : Type*} (x : X) (decode : Y → X) (valid : Y → Prop)
    (group : I → J) (tag : Y → J) (W : Y → Prop) (hit : Y → I → Prop)
    (same : X → I → Prop) (L A : ℝ)
    (scale : 1 ≤ A) (length : 0 ≤ L)
    (slots : ∀ j, (∑ i, if group i = j then (1:ℝ) else 0) ≤ L)
    (agrees : ∀ y i, hit y i → same (decode y) i)
    (align : ∀ y i, decode y = x → hit y i → group i = tag y ∧ valid y)
    (verify : ∀ y, decode y = x → valid y → W y)
    (code : ∀ z, z ≠ x → 2 * A * (∑ i, if same z i then (1:ℝ) else 0) ≤ L) :
    (∀ y, hits hit y ≤ L) ∧ (∀ y, ¬ W y → 2 * A * hits hit y ≤ L) := by
  have weak (y : Y) (bad : decode y ≠ x) : 2 * A * hits hit y ≤ L := by
    refine le_trans ?_ (code _ bad)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Finset.sum_le_sum
    intro i _
    by_cases h : hit y i
    · rw [if_pos h, if_pos (agrees _ _ h)]
    · rw [if_neg h]
      split <;> norm_num
  constructor
  · intro y
    by_cases h : decode y = x
    · refine le_trans ?_ (slots (tag y))
      apply Finset.sum_le_sum
      intro i _
      by_cases a : hit y i
      · rw [if_pos a, if_pos (align y i h a).1]
      · rw [if_neg a]
        split <;> norm_num
    · have p : 0 ≤ hits hit y := Finset.sum_nonneg (fun _ _ => by split <;> norm_num)
      exact (le_mul_of_one_le_left p (by linarith : 1 ≤ 2 * A)).trans (weak y h)
  · intro y w
    by_cases h : decode y = x
    · have vac : hits hit y = 0 := by
        apply Finset.sum_eq_zero
        exact fun i _ => if_neg fun t => w (verify y h (align y i h t).2)
      simpa only [vac, mul_zero] using length
    · exact weak y h

#print axioms row_bounds

#print axioms count
#print axioms tight
#print axioms read_word

end SupportedProofs
