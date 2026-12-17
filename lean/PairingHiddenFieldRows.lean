import JointAdviceMaskPairs
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/- One side can be a whole vector of hidden signs, with no dimensional
loss. The remaining sum involves only a public row product and the phase
at a single scaled difference. -/
namespace HiddenRows

open Finset

variable {K I : Type*} [Field K] [Fintype K] [Fintype I]

theorem pairSum (s : K → ℝ) (mulSign : ∀ x y, s x * s y = s (x-y))
    (A : K → K → ℝ) (f g : K → I → ℝ)
    (hf : ∀ u, ∑ i, (f u i)^2 ≤ 1) (hg : ∀ v, ∑ i, (g v i)^2 ≤ 1) :
    (∑ p : K × I, g p.1 p.2 *
      ∑ u : K, s (u * p.1) * A u p.1 * f u p.2)^2 ≤
      (Fintype.card K : ℝ) * ∑ u : K, ∑ w : K,
        |∑ v : K, s ((u-w)*v) * A u v * A w v| := by
  let cap := fun u w : K => |∑ v : K, s ((u-w)*v) * A u v * A w v|
  let y := fun u : K => fun p : K × I => s (u*p.1) * A u p.1 * f u p.2
  have pairs (u w : K) : ∑ p, y u p * y w p ≤ cap u w := by
    have id : ∑ p, y u p * y w p =
        (∑ v : K, s ((u-w)*v) * A u v * A w v) * ∑ i, f u i * f w i := by
      rw [Fintype.sum_prod_type, sum_mul]
      apply sum_congr rfl
      intro v _
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      change s (u*v) * A u v * f u i * (s (w*v) * A w v * f w i) = _
      rw [sub_mul, ← mulSign]
      ring
    have h : |∑ i, f u i * f w i| ≤ 1 := by
      have e := (sum_mul_sq_le_sq_mul_sq univ (f u) (f w)).trans
        (mul_le_mul (hf u) (hf w) (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one)
      apply abs_le.mpr
      constructor <;> nlinarith
    rw [id]
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have h := JointAdviceMaskPairs.ordered (fun _ : K => 1)
      (fun p : K × I => g p.1 p.2) y cap (fun _ => zero_le_one) pairs
  simp only [one_mul] at h
  refine h.trans ?_
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
  rw [Fintype.sum_prod_type]
  simpa using (sum_le_sum (s := (univ : Finset K)) fun v _ => hg v)

#print axioms HiddenRows.pairSum

end HiddenRows
