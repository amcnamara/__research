import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Clock inversion for a long product through one fixed change of basis.
All operations at time j depend only on the coordinates through time j,
so both inverse identities hold on each finite leading principal block. -/

namespace HistoryOfObliqueClauseLabels
open Finset
noncomputable section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def rhs (T : ℕ → E →ₗ[ℝ] E) (x : ℕ → E) : ℕ → E
  | 0 => x 0
  | j+1 => x (j+1) - T j (x j)

def solve (T : ℕ → E →ₗ[ℝ] E) (b : ℕ → E) : ℕ → E
  | 0 => b 0
  | j+1 => b (j+1) + T j (solve T b j)

def visit (T : ℕ → E →ₗ[ℝ] E) (a : E) : ℕ → E
  | 0 => a
  | j+1 => T j (visit T a j)

variable (T : ℕ → E →ₗ[ℝ] E)
theorem left (x : ℕ → E) : solve T (rhs T x) = x := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih => rw [solve, rhs, ih, sub_add_cancel]

theorem right (b : ℕ → E) : rhs T (solve T b) = b := by
  funext j
  cases j with
  | zero => rfl
  | succ j => rw [rhs, solve, add_sub_cancel_right]

theorem corner (a : E) (j : ℕ) :
    solve T (fun i => if i = 0 then a else 0) j = visit T a j := by
  induction j with
  | zero => simp [solve, visit]
  | succ j ih => simp [solve, visit, ih]

theorem changed (J : F →ₗ[ℝ] E) (K : E →ₗ[ℝ] F)
    (inv : ∀ x, K (J x) = x) (U : ℕ → F →ₗ[ℝ] F)
    (step : ∀ i x, T i x = J (U i (K x))) (a : F) (i : ℕ) :
    visit T (J a) i = J (visit U a i) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [visit, visit, step, ih, inv]

/-- The inverse costs the basis distortion times length, even though the
individual steps may have norm larger than one. -/
theorem clock (J : F →ₗ[ℝ] E) (K : E →ₗ[ℝ] F)
    (inv : ∀ x, J (K x) = x) (contract : ∀ i x, ‖K (T i x)‖ ≤ ‖K x‖)
    (A B : ℝ) (pos : 0 ≤ A)
    (upper : ∀ y, ‖J y‖ ≤ A * ‖y‖) (lower : ∀ x, ‖K x‖ ≤ B * ‖x‖)
    (b : ℕ → E) (n : ℕ) :
    (∑ i ∈ range n, ‖solve T b i‖ ^ 2) ≤
     (n * A * B) ^ 2 * ∑ i ∈ range n, ‖b i‖ ^ 2 := by
  have pre (i : ℕ) :
      ‖K (solve T b i)‖ ≤ ∑ j ∈ range (i+1), ‖K (b j)‖ := by
    induction i with
    | zero => simp [solve]
    | succ i ih =>
      rw [solve, map_add, sum_range_succ, add_comm (∑ _j ∈ _, _)]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((contract _ _).trans ih))
  have individual (i : ℕ) (hi : i ∈ range n) :
      ‖solve T b i‖ ≤ A * B * ∑ j ∈ range n, ‖b j‖ := by
    calc
      _ = ‖J (K (solve T b i))‖ := by rw [inv]
      _ ≤ A * ‖K (solve T b i)‖ := upper _
      _ ≤ A * (∑ j ∈ range n, ‖K (b j)‖) := by
        apply mul_le_mul_of_nonneg_left _ pos
        exact (pre i).trans (sum_le_sum_of_subset_of_nonneg
          (range_mono (mem_range.mp hi)) (by intros; exact norm_nonneg _))
      _ ≤ A * (∑ j ∈ range n, B * ‖b j‖) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => lower _) pos
      _ = _ := by rw [← mul_sum, mul_assoc]
  have h := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ)) (fun j => ‖b j‖)
  simp only [one_pow, one_mul, sum_const, card_range, nsmul_eq_mul, mul_one] at h
  calc
    _ ≤ ∑ _i ∈ range n, (A * B * ∑ j ∈ range n, ‖b j‖) ^ 2 :=
      sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (individual i hi) _
    _ = (n : ℝ) * ((A*B)^2 * (∑ j ∈ range n, ‖b j‖)^2) := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_pow (A * B)]
    _ ≤ (n : ℝ) * ((A*B)^2 * ((n : ℝ) * ∑ j ∈ range n, ‖b j‖^2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (sq_nonneg _))
        (Nat.cast_nonneg _)
    _ = _ := by ring

end
end HistoryOfObliqueClauseLabels
#print axioms HistoryOfObliqueClauseLabels.left
#print axioms HistoryOfObliqueClauseLabels.right
#print axioms HistoryOfObliqueClauseLabels.corner
#print axioms HistoryOfObliqueClauseLabels.changed
#print axioms HistoryOfObliqueClauseLabels.clock
