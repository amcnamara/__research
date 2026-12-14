import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MessageEntropyKernel
open Finset
open scoped InnerProductSpace
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared tails at all thresholds, for arbitrary real costs.
    Peel off the shortest interval at each step. -/
theorem positive (s : Finset ι) (v : ι → E) (t : ι → ℝ) (ht : ∀ i ∈ s, 0 ≤ t i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, min (t i) (t j) * ⟪v i, v j⟫_ℝ := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|hs
    · simp
    obtain ⟨a, ha, low⟩ := s.exists_min_image t hs
    let f (i j : ι) := min (t i - t a) (t j - t a) * ⟪v i, v j⟫_ℝ
    have small : 0 ≤ ∑ i ∈ s.erase a, ∑ j ∈ s.erase a, f i j :=
      ih _ (erase_ssubset ha) (fun i => t i - t a)
        (fun i hi => sub_nonneg.mpr (low _ (mem_of_mem_erase hi)))
    have ext : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j := by
      rw [← add_sum_erase s _ ha]
      have za : ∑ j ∈ s, f a j = 0 := sum_eq_zero fun j hj => by
        simp only [f, sub_self, min_eq_left (sub_nonneg.mpr (low j hj)), zero_mul]
      rw [za, zero_add]
      refine small.trans_eq (sum_congr rfl fun i hi => ?_)
      rw [← add_sum_erase s (f i) ha]
      simp only [f, sub_self, min_eq_right (sub_nonneg.mpr (low i (mem_of_mem_erase hi))),
        zero_mul, zero_add]
    have diag := mul_nonneg (ht a ha) (sq_nonneg ‖∑ i ∈ s, v i‖)
    refine (add_nonneg diag ext).trans_eq ?_
    rw [← real_inner_self_eq_norm_sq, sum_inner, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [f]
    rcases le_total (t i) (t j) with h|h
    · rw [min_eq_left h, min_eq_left (sub_le_sub_right h _)]
      ring
    · rw [min_eq_right h, min_eq_right (sub_le_sub_right h _)]
      ring

/-- Adjoin one frequency at the cutoff with the negative error vector.
    The right hand side equals the true entropy bill by phase orthogonality. -/
theorem cutoff [Fintype ι] (v : ι → E) (t : ι → ℝ) (ht : ∀ i, 0 ≤ t i)
    (L : ℝ) (hl : 0 < L) :
    L * ‖∑ i, (min (t i) L / L) • v i‖ ^ 2 ≤
      ∑ i, ∑ j, min (t i) (t j) * ⟪v i, v j⟫_ℝ := by
  let z := ∑ i, (min (t i) L / L) • v i
  have cross : ∑ i, min (t i) L * ⟪v i, z⟫_ℝ = L * ‖z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    conv_rhs =>
      arg 2
      lhs
      change ∑ i, (min (t i) L / L) • v i
    rw [sum_inner, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, ← mul_assoc, mul_div_cancel₀ _ hl.ne']
  let g : Option ι → E := fun i => i.elim (-z) v
  let u : Option ι → ℝ := fun i => i.elim L t
  have main := positive univ g u (by rintro (_|i) _; exact hl.le; exact ht i)
  simp only [Fintype.sum_option, g, u, Option.elim_none, Option.elim_some,
    min_self, inner_neg_left, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq,
    mul_neg, sum_neg_distrib, sum_add_distrib] at main
  have other : ∑ i, min L (t i) * ⟪z, v i⟫_ℝ = L * ‖z‖^2 := by
    refine Eq.trans (sum_congr rfl fun i _ => ?_) cross
    rw [min_comm, real_inner_comm]
  rw [cross, other] at main
  change L * ‖z‖^2 ≤ _
  linarith

/-- A unitary path has zero autocorrelation at every nonzero frequency
    difference. Weighting these zeros by the absolute difference gives
    the hypothesis. This identity preserves the off-diagonal contributions. -/
theorem bill [Fintype ι] (v : ι → E) (t : ι → ℝ)
    (cancel : ∑ i, ∑ j, |t i - t j| * ⟪v i, v j⟫_ℝ = 0) :
    ∑ i, ∑ j, min (t i) (t j) * ⟪v i, v j⟫_ℝ =
      ⟪∑ i, t i • v i, ∑ i, v i⟫_ℝ := by
  have a : ∑ i, ∑ j, t i * ⟪v i, v j⟫_ℝ =
      ⟪∑ i, t i • v i, ∑ i, v i⟫_ℝ := by
    rw [sum_inner]
    simp only [inner_sum, real_inner_smul_left]
  have b : ∑ i, ∑ j, t j * ⟪v i, v j⟫_ℝ =
      ⟪∑ i, t i • v i, ∑ i, v i⟫_ℝ := by
    rw [sum_comm]
    refine Eq.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_) a
    rw [real_inner_comm]
  have c : 2 * (∑ i, ∑ j, min (t i) (t j) * ⟪v i, v j⟫_ℝ) =
      (∑ i, ∑ j, t i * ⟪v i, v j⟫_ℝ) + (∑ i, ∑ j, t j * ⟪v i, v j⟫_ℝ)
      - ∑ i, ∑ j, |t i - t j| * ⟪v i, v j⟫_ℝ := by
    simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases le_total (t i) (t j) with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  rw [a, b, cancel] at c
  linarith

#print axioms MessageEntropyKernel.bill
#print axioms MessageEntropyKernel.positive
#print axioms MessageEntropyKernel.cutoff
end MessageEntropyKernel
