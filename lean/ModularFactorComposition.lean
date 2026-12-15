import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring

/-! Matrix estimates needed to use opposite decompositions at separate steps.
All parameters are bounds for squared row or column norms. -/
namespace ModularFactorComposition
open Matrix Finset
open scoped ComplexOrder

variable {ι κ α β γ : Type*} [Fintype ι] [Fintype κ]
variable [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
variable [DecidableEq β] [DecidableEq γ]

lemma scale {A : Matrix α α ℂ} (h : A.PosSemidef)
    {b : ℝ} (hb : 0 ≤ b) : (b • A).PosSemidef := by
  have e := h.mul_mul_conjTranspose_same (Real.sqrt b • (1 : Matrix α α ℂ))
  simpa only [conjTranspose_smul, star_trivial, conjTranspose_one, smul_mul,
    Matrix.mul_smul, one_mul, mul_one, smul_smul, Real.mul_self_sqrt hb] using e

omit [DecidableEq α] in
lemma psum (A : ι → Matrix α α ℂ) (h : ∀ i, (A i).PosSemidef) :
    (∑ i, A i).PosSemidef := by
  classical
  suffices ∀ s : Finset ι, (∑ i ∈ s, A i).PosSemidef from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (PosSemidef.zero : (0 : Matrix α α ℂ).PosSemidef)
  | insert i s hi ih => rw [sum_insert hi]; exact (h i).add ih

def Rows (f : ι → Matrix α β ℂ) (a : ℝ) :=
    (a • (1 : Matrix α α ℂ) - ∑ i, f i * (f i)ᴴ).PosSemidef

def Cols (f : ι → Matrix α β ℂ) (a : ℝ) :=
    Rows (fun i => (f i)ᴴ) a

omit [DecidableEq γ] in
theorem rows {f : ι → Matrix α β ℂ} {g : κ → Matrix β γ ℂ}
    {a b : ℝ} (hf : Rows f a) (hg : Rows g b) (hb : 0 ≤ b) :
    Rows (fun k : ι × κ => f k.1 * g k.2) (a*b) := by
  unfold Rows at *
  have ineq := (scale hf hb).add (psum _ fun i => hg.mul_mul_conjTranspose_same (f i))
  rw [smul_sub, smul_smul, mul_comm b a] at ineq
  simp only [Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, smul_mul, Matrix.mul_one, Matrix.mul_sum, Matrix.sum_mul,
    sum_sub_distrib, ← Finset.smul_sum, Matrix.mul_assoc] at *
  rw [sub_add_sub_cancel] at ineq
  exact ineq

omit [DecidableEq α] in
theorem cols {f : ι → Matrix α β ℂ} {g : κ → Matrix β γ ℂ}
    {a b : ℝ} (hf : Cols f a) (hg : Cols g b) (ha : 0 ≤ a) :
    Cols (fun k : ι × κ => f k.1 * g k.2) (a*b) := by
  unfold Cols at *
  have h := rows hg hf ha
  unfold Rows at *
  simp only [Fintype.sum_prod_type, conjTranspose_mul, conjTranspose_conjTranspose] at *
  rw [mul_comm b a, sum_comm] at h
  exact h

end ModularFactorComposition
#print axioms ModularFactorComposition.rows
#print axioms ModularFactorComposition.cols
