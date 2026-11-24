import PhysicalPnp.VerifierMaskSlotPreparation
import Mathlib.Data.Matrix.Block

/-! A two-level unitary acts on a selected Boolean pair of local symbols
and extends by the identity on its orthogonal complement. -/
namespace PhysicalPnp.VerifierMaskSlotPreparation

open QuantumSearchRegister (mode)
open QuantumSiteAlgebra (site)
open scoped BigOperators Matrix
noncomputable section

private abbrev Other (e : Bool ↪ A) := {v : A // v∉Set.range e}

private def split (e : Bool ↪ A) : (Bool ⊕ Other e) ≃ A := by
  classical
  exact (Equiv.sumCongr (Equiv.ofInjective e e.injective) (Equiv.refl _)).trans (Equiv.sumCompl (·∈Set.range e))

private def block {A : Type*} [Fintype A] [DecidableEq A] (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup (Bool⊕A) ℂ := by
  refine ⟨Matrix.fromBlocks U.val 0 0 1,Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  have old:=Matrix.mem_unitaryGroup_iff.mp U.property
  rw [Matrix.star_eq_conjTranspose] at old ⊢
  simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,old]

def extendGate {A : Type*} [Fintype A] [DecidableEq A] (e : Bool ↪ A) (U : Matrix.unitaryGroup Bool ℂ) :
    Matrix.unitaryGroup A ℂ := by
  classical
  let B:=block (A:=Other e) U
  let g:=(split e).symm
  refine ⟨B.val.submatrix g g,Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  have old:=Matrix.mem_unitaryGroup_iff.mp B.property
  rw [Matrix.star_eq_conjTranspose] at old ⊢
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,old,Matrix.submatrix_one_equiv]

private theorem entry {A : Type*} [Fintype A] [DecidableEq A] (e : Bool ↪ A)
    (U : Matrix.unitaryGroup Bool ℂ) (a b : Bool⊕Other e) :
    (extendGate e U).val (split e a) (split e b)=(block (A:=Other e) U).val a b := by
  classical
  simp [extendGate,Matrix.submatrix]

/-- Expand the action of one local symbol matrix on a computational basis ket. -/
theorem site_mode {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] (i : I)
    (M : Matrix A A ℂ) (x : I→A) :
    site i M (mode x)=∑v : A,M v (x i) • mode (Function.update x i v) := by
  classical
  ext1 y
  rw [QuantumSiteAlgebra.site_apply,QuantumSearchRegister.at_sum]
  have updated (z t : I→A) (v : A) : Function.update z i v=t ↔ v=t i ∧ ∀j,j≠i → z j=t j := by
    constructor
    · intro eq
      exact ⟨by simpa using congrFun eq i,fun j h=>by simpa [Function.update_of_ne h] using congrFun eq j⟩
    · rintro ⟨rfl,apart⟩
      funext j
      by_cases same : j=i
      · subst j; exact Function.update_self ..
      · rw [Function.update_of_ne same]; exact apart j same
  by_cases agree_ : ∀j,j≠i → y j=x j
  · have rev : ∀j,j≠i → x j=y j := fun j hj=>(agree_ j hj).symm
    have left (v : A) : Function.update y i v=x ↔ v=x i := (updated _ _ _).trans ⟨And.left,fun h=>⟨h,agree_⟩⟩
    have right (v : A) : y=Function.update x i v ↔ v=y i := (eq_comm.trans (updated _ _ _)).trans ⟨And.left,fun h=>⟨h,rev⟩⟩
    simp [mode,EuclideanSpace.single_apply,PiLp.smul_apply,left,right,mul_ite,ite_mul]
  · have rev : ¬∀j,j≠i → x j=y j := fun h=>agree_ (fun j hj=>(h j hj).symm)
    have left (v : A) : Function.update y i v≠x := fun h=>agree_ ((updated _ _ _).mp h).2
    have right (v : A) : y≠Function.update x i v := fun h=>rev ((updated _ _ _).mp h.symm).2
    simp [mode,EuclideanSpace.single_apply,PiLp.smul_apply,left,right]

theorem two_level_mode {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    (i : I) (e : Bool ↪ A) (U : Matrix.unitaryGroup Bool ℂ) (x : I→A) (b : Bool) (atSite : x i=e b) :
    site i (extendGate e U).val (mode x)=∑v : Bool,U.val v b • mode (Function.update x i (e v)) := by
  classical
  rw [site_mode,atSite,←(split e).sum_comp (fun a=>(extendGate e U).val a (e b) • mode (Function.update x i a)),
    Fintype.sum_sum_type]
  change (∑v : Bool,(extendGate e U).val (split e (.inl v)) (split e (.inl b)) • _) +
    (∑v : Other e,(extendGate e U).val (split e (.inr v)) (split e (.inl b)) • _)=_
  simp only [entry,block,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₂₁,Matrix.zero_apply,
    zero_smul,Finset.sum_const_zero,add_zero]
  rfl

end
end PhysicalPnp.VerifierMaskSlotPreparation
