import PhysicalPnp.VerifierMaskSlotSuperposition
import PhysicalPnp.QuantumSearchDecisionBitsBorn

/-! Exactly one single-qubit Hadamard is applied per public literal-sign
address. The proof begins with all private bits zero on the given file. -/
namespace PhysicalPnp.VerifierMaskSlotPreparation

open QuantumSiteAlgebra (H Op site)
open QuantumSearchRegister (mode)
open VerifierProjectionLine.Superposition (Mask amplitude state)
open private scale hadamardMatrix from PhysicalPnp.QuantumSearchDecisionBitsBorn
open scoped BigOperators

noncomputable section

def gate {I : Type*} [DecidableEq I] (i : I) : Op I Bool :=
  site i QuantumSearchDecisionBits.hadamard.val

theorem gate_local {I : Type*} [DecidableEq I] (i : I) :
    gate i ∈ QuantumSiteAlgebra.algebra Bool {i} := QuantumSiteAlgebra.site_mem _ (by simp) _

def run {I : Type*} [DecidableEq I] : List I→Op I Bool
  | []=>1
  | i::is=>gate i * run is

private def Inside {I : Type*} [DecidableEq I] (s : Finset I) (m : I→Bool) :=
  ∀j,j∉s → m j=false

private def flat {I : Type*} [Fintype I] [DecidableEq I] (s : Finset I) : H I Bool := by
  classical
  exact QuantumSearchHybrid.pack (fun m=>if Inside s m then amplitude s.card else 0)

private theorem amp_succ (n : ℕ) : scale*amplitude n=amplitude (n+1) := by
  unfold scale amplitude
  rw [pow_succ,Real.sqrt_mul (by positivity)]
  simp [mul_comm]

private theorem flat_zero {I : Type*} [Fintype I] [DecidableEq I] :
    flat (∅ : Finset I)=mode (fun _ : I=>false) := by
  classical
  ext1 m
  have same : Inside ∅ m ↔ m=(fun _=>false) := by simp [Inside,funext_iff]
  by_cases eq : m=(fun _=>false)
  · have yes:=same.mpr eq
    simp [flat,QuantumSearchHybrid.pack,yes,eq,mode,EuclideanSpace.single_apply,amplitude,Inside]
  · simp [flat,QuantumSearchHybrid.pack,same,eq,mode,EuclideanSpace.single_apply,amplitude]

private theorem add_site {I : Type*} [Fintype I] [DecidableEq I] (s : Finset I) (i : I) (fresh : i∉s) :
    gate i (flat s)=flat (insert i s) := by
  classical
  ext1 m
  have zeroBit : Inside s (Function.update m i false) ↔ Inside (insert i s) m := by
    unfold Inside
    constructor
    · intro h j absent
      have ne : j≠i := fun hj=>absent (by simp [hj])
      simpa [Function.update_of_ne ne] using h j (fun hj=>absent (Finset.mem_insert_of_mem hj))
    · intro h j absent
      by_cases eq:j=i
      · subst j; exact Function.update_self ..
      · simpa [Function.update_of_ne eq] using h j (by simp [eq,absent])
  have oneBit : ¬Inside s (Function.update m i true) := by
    intro h
    simpa using h i fresh
  rw [gate,QuantumSiteAlgebra.site_apply,Fintype.sum_bool]
  by_cases good : Inside (insert i s) m <;>
    simp [flat,QuantumSearchHybrid.pack,zeroBit,oneBit,good,Finset.card_insert_of_not_mem fresh,
      QuantumSearchDecisionBits.hadamard,hadamardMatrix,amp_succ]

private theorem exec {I : Type*} [Fintype I] [DecidableEq I] (l : List I) (unique : l.Nodup) :
    run l (mode (fun _ : I=>false))=flat l.toFinset := by
  induction l with
  | nil=>exact flat_zero.symm
  | cons i is ih=>
    rw [run,Module.End.mul_apply,ih (List.nodup_cons.mp unique).2,List.toFinset_cons]
    exact add_site _ _ (by simpa using (List.nodup_cons.mp unique).1)

def signAt (x : Word) (i : Fin x.length) : Bool :=
  (VerifierMaskSlots.slots .top x)[i.val]'(by simp)

def schedule (x : Word) : List (Fin x.length) := (List.finRange x.length).filter (signAt x)

theorem schedule_length (x : Word) : (schedule x).length=VerifierMaskSlotSuperposition.h x := by
  have spelled : (List.finRange x.length).map (signAt x)=VerifierMaskSlots.slots .top x := by
    apply List.ext_getElem <;> simp [signAt]
  unfold VerifierMaskSlotSuperposition.h schedule
  rw [←spelled,←List.countP_eq_length_filter,List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro i _
  simp

theorem schedule_nodup (x : Word) : (schedule x).Nodup := (List.nodup_finRange _).filter _

private theorem right_support (x : Word) (m : Mask x.length) :
    Inside (schedule x).toFinset m ↔ m∈VerifierMaskSlotSuperposition.pool x := by
  rw [VerifierMaskSlotSuperposition.allowed]
  constructor
  · intro raw i yes
    by_cases hi:signAt x i=true
    · simpa [signAt,List.getElem?_eq_getElem] using hi
    · have off : m i=false := raw i (by simpa [schedule] using hi)
      simp [yes] at off
  · intro raw i notin
    cases yn : m i with
    | false=>rfl
    | true=>
      have marked : signAt x i=true := by simpa [signAt,List.getElem?_eq_getElem] using raw i yn
      exact False.elim (notin (by simp [schedule,marked]))

theorem register (x : Word) (m : Mask x.length) :
    run (schedule x) (mode (fun _=>false)) m=VerifierMaskSlotSuperposition.coeff x m := by
  rw [exec _ (schedule_nodup x)]
  simp [flat,QuantumSearchHybrid.pack,right_support,VerifierMaskSlotSuperposition.coeff,
    List.toFinset_card_of_nodup (schedule_nodup x),schedule_length]

/-- The clean loader extends linearly to an isometry on the private register.
Equal amplitudes on kets with one public file retain their full inner products. -/
def load (x : Word) : H (Fin x.length) Bool →ₗᵢ[ℂ] VerifierProjectionLine.Superposition.H x.length where
  toFun ψ:=state x (fun m=>ψ m)
  map_add' ψ φ:=by simp [state,PiLp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' c ψ:=by simp [state,PiLp.smul_apply,Finset.smul_sum,smul_smul]
  norm_map' ψ:=by
    have eq:=VerifierProjectionLine.Superposition.state_mass x (fun m=>ψ m)
    rw [←PiLp.norm_sq_eq_of_L2] at eq
    change ‖state x (fun m=>ψ m)‖=‖ψ‖
    nlinarith [norm_nonneg ψ,norm_nonneg (state x (fun m=>ψ m))]

theorem prepares (x : Word) :
    load x (run (schedule x) (mode (fun _=>false)))=VerifierMaskSlotSuperposition.input x :=
  congrArg (state x) (funext (register x))

end
end PhysicalPnp.VerifierMaskSlotPreparation
