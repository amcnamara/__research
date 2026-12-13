import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Real.Basic

namespace MergedOneSidedCorrection

theorem shifted_arm (u β : ℝ) (d : ℕ) (h : β * 2^d = 1)
    (small : u^d < 1) :
    (1-u^d) * ((1-β) / (1-β*(2*u)^d)) = 1-β := by
  rw [mul_pow, ← mul_assoc β, h, one_mul]
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr small.ne')

theorem partition (β A q : ℝ) (hb' : β < 1)
    (ha : A ≤ 1) (hq : β * A < q) (hq' : q ≤ A) :
    0 < (q - β*A)/(1-β) ∧ (q - β*A)/(1-β) ≤ 1 ∧
    β * A + (1-β) * ((q - β*A)/(1-β)) = q := by
  have h : 0 < 1-β := sub_pos.mpr hb'
  refine ⟨div_pos (sub_pos.mpr hq) h, ?_, ?_⟩
  · rw [div_le_iff₀ h]
    linarith [mul_nonneg h.le (sub_nonneg.mpr ha)]
  · rw [mul_div_cancel₀ _ h.ne']
    ring

noncomputable def continueAll (start : ℝ) : List ℝ → ℝ
  | [] => 1
  | x :: xs => x/start * continueAll x xs

theorem telescope (xs : List ℝ) (a : ℝ) (ha : 0 < a)
    (pos : ∀ x ∈ xs, 0 < x) :
    a * continueAll a xs = xs.foldl (fun _ x => x) a := by
  induction xs generalizing a with
  | nil => simp [continueAll]
  | cons x xs ih =>
    rw [continueAll, ← mul_assoc, mul_div_cancel₀ _ ha.ne', List.foldl_cons]
    exact ih x (pos x (by simp)) (by
      intro y hy
      exact pos y (by simp [hy]))

#print axioms shifted_arm
#print axioms partition
#print axioms telescope
end MergedOneSidedCorrection
