import PhysicalPnp.IsingTwoTrackVerifier

/-! An explicit inactive state for every compiled formula. Rounding a
physical assignment of strictly smaller energy produces an actual model. -/

namespace PhysicalPnp.IsingImprovement

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State source energy floor base)
open IsingSelectorRecords (vertex)

def sector (F : Formula d) (pin side : Bool) :
    IsingGaugeGrid.GroundAt F (IsingGaugeGrid.referenceSite F) pin side ≃ LocalReferenceSpin.GroundAt F side :=
  (IsingGaugeGrid.local_ground_equiv F pin side).trans
    ((IsingGrid.groundEquiv F side).trans (PlanarVerifierReadout.groundEquiv F side))

def inactive (F : Formula d) : IsingGaugeGrid.GroundAt F (IsingGaugeGrid.referenceSite F) false false :=
  (sector F false false).symm ((LocalReferenceSpin.inactiveEquiv F).symm ())

def active (F : Formula d) (a : ParsimoniousCNF.Models F) : IsingGaugeGrid.GroundAt F (IsingGaugeGrid.referenceSite F) false true :=
  (sector F false true).symm ((LocalReferenceSpin.activeEquiv F).symm a)

def pack (F : Formula d) (x : IsingGaugeGrid.State F) : State F := IsingListPatch.lift (source F) (x ∘ (vertex F).symm)

theorem pack_energy (F : Formula d) (x : IsingGaugeGrid.State F) : energy F (pack F x)=base F+2*IsingGaugeDecision.energy F x := by
  have back : (x ∘ (vertex F).symm) ∘ vertex F=x := by funext i; simp
  unfold energy pack
  rw [IsingListPatch.lift_energy,IsingTwoTrackVerifier.source_energy,back]
  rfl

/-- The inverse of the off-sector equivalence starts with zero logical bits.
The grid wires, gate values, false gauge and cable interiors are filled by
the corresponding encoders. -/
def reference (F : Formula d) : State F := pack F (inactive F).val
def modelState (F : Formula d) (a : ParsimoniousCNF.Models F) : State F := pack F (active F a).val

theorem reference_energy (F : Formula d) : energy F (reference F)=floor F+2 := by
  rw [reference,pack_energy,IsingGaugeDecision.energy,IsingGaugeDecision.selector_cost,
    (inactive F).property.2.1,(inactive F).property.2.2]
  simp [floor,Nat.mul_add,Nat.add_assoc]

theorem model_energy (F : Formula d) (a : ParsimoniousCNF.Models F) : energy F (modelState F a)=floor F := by
  rw [modelState,pack_energy,IsingGaugeDecision.energy,IsingGaugeDecision.selector_cost,
    (active F a).property.2.1,(active F a).property.2.2]
  simp [floor]

def decodeGauge (F : Formula d) (x : State F) : IsingGaugeGrid.State F := IsingListPatch.rounded (source F) x ∘ vertex F

theorem round_bound (F : Formula d) (x : State F) : base F+2*IsingGaugeDecision.energy F (decodeGauge F x)≤energy F x := by
  have h := IsingListPatch.rounded_le (source F) x
  rw [IsingTwoTrackVerifier.source_energy] at h
  exact h

/-- Even a one-unit improvement on the two-unit physical gap rounds to
the exact lower energy of the integer-valued selector network. -/
theorem decoder_floor (F : Formula d) (x : State F) (better : energy F x<energy F (reference F)) :
    IsingGaugeDecision.energy F (decodeGauge F x)=IsingGrid.offset F := by
  rw [reference_energy,floor] at better
  have lo := IsingGaugeDecision.floor_le F (decodeGauge F x)
  have bound := round_bound F x
  omega

def modelOfImprovement (F : Formula d) (x : State F) (better : energy F x<energy F (reference F)) : ParsimoniousCNF.Models F :=
  let z := IsingGaugeDecision.lowestEquiv F ⟨decodeGauge F x,decoder_floor F x better⟩
  LocalReferenceSpin.activeEquiv F (sector F z.1 true z.2)

def certificateOfImprovement (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (s : State (ParsimoniousCNF.verifierCNF V x w t))
    (better : energy _ s<energy _ (reference (ParsimoniousCNF.verifierCNF V x w t))) : Thermal.AcceptingCertificates V x w t :=
  ParsimoniousCNF.verifierModelsEquiv V x w t total (modelOfImprovement _ s better)

theorem improvement_iff_model (F : Formula d) : (∃ x,energy F x<energy F (reference F)) ↔ Nonempty (ParsimoniousCNF.Models F) := by
  constructor
  · rintro ⟨s,h⟩
    exact ⟨modelOfImprovement F s h⟩
  · rintro ⟨a⟩
    exact ⟨modelState F a,by rw [model_energy,reference_energy]; omega⟩

end PhysicalPnp.IsingImprovement
