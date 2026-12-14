import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/- X is restricted to the positive conditional support of one retained
   record. The marginal mass μ on that support need not sum to one. -/
namespace ObservableCubicCover
open Finset Real
variable {X L : Type*} [Fintype X] [Fintype L]

theorem lineSum (μ w : X → ℝ) (A : X → Prop) [DecidablePred A]
    (hμ : ∀ x, 0 < μ x) (hw : ∀ x, 0 < w x)
    (hd : ∀ x, A x → (∑ y, if A y then μ y else 0) ≤ w x) :
    (∑ x, if A x then μ x / w x else 0) ≤ 1 := by
  by_cases h : ∃ x, A x
  · obtain ⟨x,hx⟩ := h
    let b := ∑ y, if A y then μ y else 0
    have hb : 0 < b := by
      refine sum_pos' (fun y _ => ?_) ⟨x, mem_univ x, ?_⟩
      · split
        · exact (hμ y).le
        exact le_rfl
      simpa [hx] using hμ x
    apply le_of_mul_le_mul_right _ hb
    rw [one_mul, sum_mul]
    refine sum_le_sum fun y _ => ?_
    split
    · rename_i hy
      exact (mul_le_mul_of_nonneg_left (hd y hy)
        (div_pos (hμ y) (hw y)).le).trans_eq (div_mul_cancel₀ _ (hw y).ne')
    simp
  push_neg at h
  simp [h]

/-- Natural logs. Divide both sides by log 2 to charge bits. -/
theorem record (μ ν w : X → ℝ) (f : L → ℝ) (A : X → L → Prop)
    [∀ x l, Decidable (A x l)] (hμ : ∀ x, 0 < μ x) (hν : ∀ x, 0 < ν x)
    (hw : ∀ x, 0 < w x) (hn : ∑ x, ν x = 1) (hf : ∀ l, 0 ≤ f l)
    (cover : ∀ x, 1 ≤ ∑ l, if A x l then f l else 0)
    (dom : ∀ x l, A x l → (∑ y, if A y l then μ y else 0) ≤ w x)
    (K : ℝ) (hk : 0 < K) (price : ∑ l, f l ≤ K) :
    (∑ x, ν x * log (μ x / w x / ν x)) ≤ log K := by
  have bound : ∑ x, μ x / w x ≤ K := by
    calc
      _ ≤ ∑ x, μ x / w x * ∑ l, if A x l then f l else 0 :=
        sum_le_sum fun x _ => le_mul_of_one_le_right (div_pos (hμ x) (hw x)).le (cover x)
      _ = ∑ l, (∑ x, if A x l then μ x / w x else 0) * f l := by
        simp_rw [mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
        rw [sum_comm]
      _ ≤ ∑ l, f l := sum_le_sum fun l _ =>
        mul_le_of_le_one_left (hf l) (lineSum μ w (fun x => A x l) hμ hw
          (fun x hx => dom x l hx))
      _ ≤ K := price
  have point (x : X) : ν x * log (μ x / w x / ν x) ≤
      μ x / w x / K - ν x + ν x * log K := by
    have pos := div_pos (div_pos (hμ x) (hw x)) (hν x)
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos pos hk)) (hν x).le
    rw [log_div pos.ne' hk.ne', mul_sub, mul_sub, mul_one] at h
    have cancel : ν x * (μ x / w x / ν x / K) = μ x / w x / K := by
      rw [← mul_div_assoc, mul_div_cancel₀ _ (hν x).ne']
    rw [cancel] at h
    linarith
  apply (sum_le_sum (fun x (_ : x ∈ univ) => point x)).trans
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hn]
  simp_rw [div_eq_mul_inv _ K, ← sum_mul]
  rw [← div_eq_mul_inv]
  linarith [div_le_one_of_le₀ bound hk.le]

#print axioms record
end ObservableCubicCover
