import PhysicalPnp.VerifierMaskHornPaddingMassRepeat
import PhysicalPnp.VerifierMaskHornRepeatSAT

/-! The fixed native writer uses the same zero-name row once per raw input
bit. Both endpoints concern the actual output of that writer. -/
namespace PhysicalPnp.VerifierMaskHornRepeat

open VerifierProjectionLine (Fiber)
open VerifierMaskSlotSuperposition (born)
open VerifierMaskHornPaddingMass (repeat_lower repeat_upper repeat_born repeat_born_lower repeat_exact compatibleCount)

theorem repeated_mass (x : Word) :
    3^x.length*Nat.card (Fiber x true)≤Nat.card (Fiber (pad x) true) ∧
    Nat.card (Fiber (pad x) true)≤(2*3^x.length)*Nat.card (Fiber x true) := by
  rw [pad_records]
  exact ⟨repeat_lower [] _ _,repeat_upper [] _ _⟩

theorem repeated_born (x : Word) :
    (3/16:ℝ)^x.length*born x≤born (pad x) ∧ born (pad x)≤(2*(3/16:ℝ)^x.length)*born x := by
  rw [pad_records]
  exact ⟨repeat_born_lower [] _ _,repeat_born [] _ _⟩

theorem repeated_exact (R : BinarySATRaw.Formula) :
    Nat.card (Fiber (pad (BinarySATRaw.code R)) true)=3^(BinarySATRaw.code R).length*compatibleCount [] R := by
  have len:=SpectralRawFormula.code_length R
  have pos : 0<(BinarySATRaw.code R).length := by omega
  let r:=(BinarySATRaw.code R).length-1
  have size:(BinarySATRaw.code R).length=r+1 := by dsimp [r]; omega
  rw [pad_code,size]
  exact repeat_exact [] r R

end PhysicalPnp.VerifierMaskHornRepeat
