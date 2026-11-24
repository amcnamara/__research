import PhysicalPnp.QuantumSearchDecisionBits
import Mathlib.LinearAlgebra.UnitaryGroup

/-! A two-mode Hadamard, one diagonal phase query on the complete file
address register, and the inverse Hadamard. For the one-query interference
test see Cleve, Ekert, Macchiavello and Mosca, *Quantum algorithms revisited*
(1998), https://arxiv.org/abs/quant-ph/9708016. The query model supplies
coherent address access. The preparation and readout modes use only length. -/
namespace PhysicalPnp.QuantumSearchDecisionBits
open QuantumCoolingPinned (Bits)
open QuantumSearchDecisionRaw (raw)
noncomputable section

private def scale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
private theorem scale_star : (starRingEnd ℂ) scale=scale := by simp [scale]
private theorem scale_mul : scale*scale=1/2 := by
  have h : (Real.sqrt 2)⁻¹*(Real.sqrt 2)⁻¹=(2:ℝ)⁻¹ := by rw [←mul_inv,Real.mul_self_sqrt (by norm_num)]
  unfold scale
  rw [←Complex.ofReal_mul,h]
  norm_num

private def hadamardMatrix : Matrix Bool Bool ℂ := fun i j=>if i && j then -scale else scale

def hadamard : Matrix.unitaryGroup Bool ℂ := by
  refine ⟨hadamardMatrix,Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  ext i j
  cases i <;> cases j <;> norm_num [Matrix.mul_apply,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,
    Matrix.one_apply,hadamardMatrix,Fintype.sum_bool,scale_star,scale_mul]

def sign (b : Bool) : ℂ := if b then -1 else 1

def oracle (s : Word) : Matrix.unitaryGroup (Fin s.length) ℂ := by
  refine ⟨Matrix.diagonal (fun i=>sign (s.get i)),Matrix.mem_unitaryGroup_iff.mpr ?_⟩
  rw [Matrix.star_eq_conjTranspose,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases eq : i=j
  · subst j; cases h : s.get i <;> simp [sign,h,-List.get_eq_getElem]
  · simp [Matrix.diagonal,Matrix.one_apply,eq]

/-- Extend a mode vector by zero on every unaddressed file position. -/
def embed (e : Bool ↪ Fin L) (z : Bool→ℂ) (i : Fin L) : ℂ :=
  if i=e false then z false else if i=e true then z true else 0

theorem embed_port (e : Bool ↪ Fin L) (z : Bool→ℂ) (p : Bool) : embed e z (e p)=z p := by
  cases p <;> simp [embed]

theorem embed_norm (e : Bool ↪ Fin L) (z : Bool→ℂ) :
    (∑i,Complex.normSq (embed e z i))=∑p,Complex.normSq (z p) := by
  have distinct : e false≠e true := fun eq=>Bool.noConfusion (e.injective eq)
  have split (i : Fin L) : Complex.normSq (embed e z i)=
      (if i=e false then Complex.normSq (z false) else 0)+(if i=e true then Complex.normSq (z true) else 0) := by
    by_cases left : i=e false <;> by_cases right : i=e true <;> simp_all [embed]
  simp [split,Finset.sum_add_distrib,Fintype.sum_bool,add_comm]

private def initial (p : Bool) : ℂ := if p then 0 else 1

/-- The first Hadamard prepares equal amplitude at the two public addresses. -/
def prepared (L : ℕ) (large : 9≤L) : Fin L→ℂ := embed (ports L large) (hadamard.val.mulVec initial)

private theorem plus (p : Bool) : (hadamard.val.mulVec initial) p=scale := by
  cases p <;> simp [hadamard,hadamardMatrix,initial,Matrix.mulVec,dotProduct,Fintype.sum_bool]

theorem prepared_normalized (L : ℕ) (large : 9≤L) : (∑i,Complex.normSq (prepared L large i))=1 := by
  rw [prepared,embed_norm,Fintype.sum_bool,plus,plus]
  have h := congrArg Complex.re scale_mul
  simp [scale,Complex.normSq_apply,Complex.mul_re] at h ⊢
  linarith

/-- There is a single application of the full diagonal file oracle. -/
def queried (s : Word) (large : 9≤s.length) := (oracle s).val.mulVec (prepared _ large)

theorem phase_action (s : Word) (z : Fin s.length→ℂ) (i : Fin s.length) :
    (oracle s).val.mulVec z i=sign (s.get i)*z i := Matrix.mulVec_diagonal _ _ _

theorem queried_normalized (s : Word) (large : 9≤s.length) : (∑i,Complex.normSq (queried s large i))=1 := by
  rw [←prepared_normalized s.length large]
  apply Finset.sum_congr rfl
  intro i _
  rw [queried,phase_action]
  cases h : s.get i <;> simp [sign,h,-List.get_eq_getElem]

theorem occupied_subspace (s : Word) (large : 9≤s.length) :
    let e := ports _ large
    embed e (fun p=>queried s large (e p))=queried s large := by
  let e := ports s.length large
  funext i
  by_cases left : i=e false
  · subst i; exact embed_port _ _ false
  by_cases right : i=e true
  · subst i; exact embed_port _ _ true
  change embed e _ i=_
  rw [queried,phase_action]
  change embed e _ i=_*embed e _ i
  simp [embed,left,right]

/-- Read the occupied two-mode subspace in the sum/difference basis. -/
def output (s : Word) (large : 9≤s.length) : Bool→ℂ :=
  hadamard.val.mulVec (fun p=>queried s large (ports _ large p))

theorem amplitude (s : Word) (large : 9≤s.length) (j : Bool) :
    let a := s.get (ports _ large false)
    let b := s.get (ports _ large true)
    output s large j=if j=(a ^^ b) then sign a else 0 := by
  dsimp only
  have atPort (p : Bool) : queried s large (ports _ large p)=sign (s.get (ports _ large p))*scale := by
    rw [queried,phase_action,prepared,embed_port,plus]
  cases a : s.get (ports _ large false) <;> cases b : s.get (ports _ large true) <;> cases j <;>
    norm_num [output,hadamard,hadamardMatrix,Matrix.mulVec,dotProduct,Fintype.sum_bool,
      atPort,a,b,sign,scale_mul,-List.get_eq_getElem]

/-- The sum output reports SAT, so reply=true corresponds to mode false. -/
def probability (s : Word) (large : 9≤s.length) (reply : Bool) : ℝ := Complex.normSq (output s large (!reply))

theorem born (w : Bits (n+1)) (b reply : Bool) :
    probability (raw w b) (length_lower w b) reply=
      if reply=HistoryCNF.binarySATLanguage (raw w b) then 1 else 0 := by
  have val : HistoryCNF.binarySATLanguage (raw w b)=(w 0==b) :=
    Bool.eq_iff_iff.mpr ((QuantumSearchDecisionRaw.decision w b).trans beq_iff_eq.symm)
  rw [val,probability,amplitude]
  simp only [reads]
  cases a : w 0 <;> cases b <;> cases reply <;> norm_num [a,sign]

theorem certain (w : Bits (n+1)) (b : Bool) :
    probability (raw w b) (length_lower w b) (HistoryCNF.binarySATLanguage (raw w b))=1 := by simp [born]

/-- With just the public length, even arbitrary acceptance probabilities fail
to separate a matched pair with the stated bounded error. -/
theorem no_query (w : Bits (n+1)) (accept : ℕ→ℝ) :
    ¬(4/5≤accept (raw w (w 0)).length ∧ accept (raw w (!(w 0))).length≤1/5) := by
  rw [QuantumSearchDecisionRaw.same_length w (w 0) (!(w 0))]
  rintro ⟨yes,no⟩
  linarith

end
end PhysicalPnp.QuantumSearchDecisionBits
