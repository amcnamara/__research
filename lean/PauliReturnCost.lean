import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The matrix-space comparison after a coherent Pauli readout.
    Use the real Hilbert structure even for complex matrices. -/
namespace PauliReturnCost
open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I J : Type*} [Fintype I] [Fintype J]

/-- Project a test supported on the successful matrix entries onto the
whole preserved operator space. The output work is part of E. -/
theorem project (x : E) (g : I → E) (P : E →ₗ[ℝ] E)
    (symm : ∀ a b, ⟪P a, b⟫ = ⟪a, P b⟫) (idem : ∀ a, P (P a) = P a)
    (kept : P x = x) (upper : I → I → ℝ)
    (point : ∀ i j, ⟪g i, P (g j)⟫ ≤ upper i j) :
    ⟪x, ∑ i, g i⟫ ^ 2 ≤ ‖x‖ ^ 2 * ∑ i, ∑ j, upper i j := by
  let t := ∑ i, g i
  have eq : ⟪x, t⟫ = ⟪x, P t⟫ := by rw [← symm, kept]
  have le : ‖P t‖ ^ 2 ≤ ∑ i, ∑ j, upper i j := by
    rw [← real_inner_self_eq_norm_sq, symm, idem]
    unfold t
    rw [map_sum, sum_inner]
    apply sum_le_sum
    intro i _
    rw [inner_sum]
    exact sum_le_sum fun j _ => point i j
  change ⟪x, t⟫ ^ 2 ≤ _
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (sq_nonneg _))
  rw [← mul_pow]
  apply sq_le_sq'
  · have h := abs_real_inner_le_norm x (P t)
    exact (abs_le.mp h).1
  · exact real_inner_le_norm x (P t)

/-- For one fixed input displacement at most one short output displacement
survives the linear quotient check. -/
theorem unique (f : J → ℝ) (h : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j)
    (a : ℝ) (nn : 0 ≤ a) (cap : ∀ i, f i ≤ a) : ∑ i, f i ≤ a := by
  classical
  by_cases nz : ∃ i, f i ≠ 0
  · obtain ⟨i, hi⟩ := nz
    rw [sum_eq_single i]
    · exact cap i
    · intro j _ ne
      by_contra hj
      exact ne (h j i hj hi)
    · simp
  push_neg at nz
  rw [sum_eq_zero fun i _ => nz i]
  exact nn

/-- Per input shift, at most one medium shift contributes. A different
bound pays for a whole column, including all shifts with tiny support. -/
theorem shifts (A B C : I → J → ℝ) (T : Finset J) (a b c : ℝ)
    (nn : 0 ≤ b) (tiny : ∀ j ∈ T, ∑ i, A i j ≤ a)
    (zero : ∀ j ∉ T, ∀ i, A i j = 0)
    (short : ∀ i j l, B i j ≠ 0 → B i l ≠ 0 → j = l)
    (med : ∀ i j, B i j ≤ b) (long : ∀ i j, C i j ≤ c) :
    ∑ i, ∑ j, (A i j + B i j + C i j) ≤
      T.card * a + Fintype.card I * b + Fintype.card I * (Fintype.card J * c) := by
  have hA : ∑ i, ∑ j, A i j ≤ T.card * a := by
    rw [sum_comm, ← sum_subset (subset_univ T) (fun j _ hj => sum_eq_zero (fun i _ => zero j hj i))]
    simpa only [sum_const, nsmul_eq_mul] using
      (sum_le_sum tiny : (∑ j ∈ T, ∑ i, A i j) ≤ ∑ _ ∈ T, a)
  have hB : ∑ i, ∑ j, B i j ≤ Fintype.card I * b := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => unique (B i) (short i) b nn (med i))
  have hC : ∑ i, ∑ j, C i j ≤ Fintype.card I * (Fintype.card J * c) := by
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => long i j)
  simp only [sum_add_distrib]
  exact add_le_add (add_le_add hA hB) hC

#print axioms shifts
#print axioms project
#print axioms unique
end PauliReturnCost
