import PhysicalPnp.ReplicatedBath
import PhysicalPnp.WarmTerminalSectors

/-! A unit-bond reference fixture for the positive verifier calibration.
Every reference contact has degree one and its two endpoints are clamped.
All bond contacts, including the repeated ones on the measured system, count. -/

namespace PhysicalPnp.BathCalibrationContacts

open LocalReferenceSpin (Formula)
open ReplicatedBath (copies scale z)

def left (r : ℕ) := Finset.univ.filter (fun v : Fin r × Bool => v.2 = false)
def right (r : ℕ) := Finset.univ.filter (fun v : Fin r × Bool => v.2 = true)

theorem fixed_weight (r : ℕ) :
    WarmTerminal.sector (WarmTerminal.matching r) (left r) (right r) true z = z^r := by
  let x : Fin r × Bool → Bool := fun v => !v.2
  have unique (s : Fin r × Bool → Bool) : WarmTerminal.pinned (left r) (right r) true s ↔ s = x := by
    constructor
    · intro h
      funext ⟨i,b⟩
      cases b with
      | false => exact h.1 _ (by simp [left])
      | true => exact h.2 _ (by simp [right])
    · rintro rfl
      exact ⟨fun ⟨i,b⟩ hv => by simp only [x, Bool.not_eq_true']; exact (Finset.mem_filter.mp hv).2,
        fun ⟨i,b⟩ hv => by simp only [x, Bool.not_eq_false']; exact (Finset.mem_filter.mp hv).2⟩
  simp only [WarmTerminal.sector,unique,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  simp [SignedCut.energy,SignedCut.cost,WarmTerminal.matching,x,IsingSignedPatch.edgeCost,HotChain.mismatch]

def contacts (F : Formula d) := copies F * IsingTwoTrackVerifier.floor F

theorem calibrates (F : Formula d) :
    WarmTerminal.sector (WarmTerminal.matching (contacts F)) (left (contacts F)) (right (contacts F)) true z =
      scale F := fixed_weight (contacts F)

theorem size (F : Formula d) : contacts F ≤ VerifierReadoutPrecision.bonds F * copies F := by
  have upper := VerifierReadoutPrecision.energy_le F (IsingImprovement.reference F)
  rw [IsingImprovement.reference_energy] at upper
  simpa only [contacts,mul_comm (copies F)] using
    Nat.mul_le_mul_left (copies F) (show IsingTwoTrackVerifier.floor F ≤ VerifierReadoutPrecision.bonds F by omega)

theorem incident_parallel {V J : Type*} [Fintype J] [DecidableEq V] (G : SignedCut.Network V J) (r : ℕ) (i : V) :
    (GibbsPatterns.neighbors (ReplicatedBath.parallel G r) i).card = (GibbsPatterns.neighbors G i).card*r := by
  classical
  have eq : GibbsPatterns.neighbors (ReplicatedBath.parallel G r) i =
      (GibbsPatterns.neighbors G i) ×ˢ (Finset.univ : Finset (Fin r)) := by
    ext j
    simp [GibbsPatterns.neighbors,ReplicatedBath.parallel]
  rw [eq, Finset.card_product]
  simp

end PhysicalPnp.BathCalibrationContacts
