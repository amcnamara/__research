import PhysicalPnp.VerifierMaskSlotGates
import PhysicalPnp.VerifierMaskSlotRails
import PhysicalPnp.QuantumSiteAlgebraUnitary

/-! An explicit one-site Hadamard on the physical mask rail. The source
basis configuration already contains the public word and zero private bits.
The schedule names the gate addresses directly from the public file. -/
namespace PhysicalPnp.VerifierMaskSlotPreparation

open QuantumSearchRegister (mode)
open QuantumSiteAlgebra (site Op)
open VerifierProjectionLine (maskSite)
open VerifierProjectionLine.Clean (prepared)
open VerifierProjectionLine.Superposition (Mask)
open private label from PhysicalPnp.VerifierProjectionLineSuperposition
open scoped BigOperators

attribute [local irreducible] BinarySATMembership.verifier VerifierProjectionLine.Clean.prepared
noncomputable section
attribute [local instance] VerifierProjectionLine.Superposition.instDecidableEqProdAlphabetBool

def symbols : Bool ↪ Symbol := ⟨rail,rail_injective⟩

/-- The matrix is common to every file, every register size and every private address. -/
def localHadamard : Matrix.unitaryGroup Symbol ℂ := extendGate symbols QuantumSearchDecisionBits.hadamard

def railGate (n : ℕ) (i : Fin n) : Op (Fin (VerifierProjectionLine.slots n)) Symbol :=
  site (maskSite n i) localHadamard.val

theorem railGate_local (n : ℕ) (i : Fin n) : railGate n i∈QuantumSiteAlgebra.algebra Symbol {maskSite n i} :=
  QuantumSiteAlgebra.site_mem _ (by simp) _

theorem railGate_norm (n : ℕ) (i : Fin n) (ψ : VerifierProjectionLine.Superposition.H n) :
    ‖railGate n i ψ‖=‖ψ‖ := site_norm _ localHadamard _

theorem railGate_commute {n : ℕ} {i j : Fin n} (ne : i≠j) : Commute (railGate n i) (railGate n j) := by
  apply QuantumSiteAlgebra.site_commute _ _ _
  intro eq
  have value:=congrArg Fin.val eq
  change n+1+i.val=n+1+j.val at value
  exact ne (Fin.ext (by omega))

theorem load_mode (x : Word) (m : Mask x.length) : load x (mode m)=mode (prepared x (List.ofFn m) false) := by
  classical
  change (∑z : Mask x.length,mode m z • mode (label x z false))=mode (label x m false)
  have weight (z : Mask x.length) : mode m z=if z=m then 1 else 0 := by
    simp [mode,EuclideanSpace.single_apply]
  simp [weight,ite_smul]

private theorem rail_basis (x : Word) (i : Fin x.length) (m : Mask x.length) :
    railGate x.length i (load x (mode m))=load x (gate i (mode m)) := by
  rw [load_mode,railGate,localHadamard,two_level_mode _ _ _ _ (m i) (at_mask x m i),gate,site_mode,map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_smul,load_mode,update_rail]
  rfl

theorem rail_action (x : Word) (i : Fin x.length) (ψ : QuantumSiteAlgebra.H (Fin x.length) Bool) :
    railGate x.length i (load x ψ)=load x (gate i ψ) := by
  rw [←QuantumSearchRegister.expand ψ]
  simp only [map_sum,map_smul,rail_basis]

def railRun (n : ℕ) : List (Fin n)→Op (Fin (VerifierProjectionLine.slots n)) Symbol
  | []=>1
  | i::is=>railGate n i * railRun n is

private theorem run_load (x : Word) (ls : List (Fin x.length)) (ψ : QuantumSiteAlgebra.H (Fin x.length) Bool) :
    railRun x.length ls (load x ψ)=load x (run ls ψ) := by
  induction ls with
  | nil=>rfl
  | cons i is ih=>rw [railRun,run,Module.End.mul_apply,Module.End.mul_apply,ih,rail_action]

/-- A physical basis ket with the public file already loaded, zero private
bits and clean auxiliary cells becomes the specified coherent input. -/
theorem physical_prepares (x : Word) : railRun x.length (schedule x)
    (mode (prepared x (List.replicate x.length false) false))=VerifierMaskSlotSuperposition.input x := by
  have zero : List.ofFn (fun _ : Fin x.length=>false)=List.replicate x.length false := by simp
  rw [←zero,←load_mode,run_load,prepares]

/-- The existing clean verifier then reads its acceptance flag with the
slot-normalized Born probability. -/
theorem physical_born (x : Word) :
    ‖VerifierProjectionLine.Superposition.projector x.length
      ((VerifierProjectionLine.Superposition.unitary x.length : Module.End ℂ _)
       (railRun x.length (schedule x) (mode (prepared x (List.replicate x.length false) false))))‖^2=
      (Nat.card (VerifierProjectionLine.Fiber x true):ℝ)/(2:ℝ)^VerifierMaskSlotSuperposition.h x := by
  rw [physical_prepares]
  exact VerifierMaskSlotSuperposition.born_count x

end
end PhysicalPnp.VerifierMaskSlotPreparation
