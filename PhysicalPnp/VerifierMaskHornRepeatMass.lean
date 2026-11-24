import PhysicalPnp.VerifierMaskHornRepeatSAT
import PhysicalPnp.VerifierMaskHornPaddingMassSlots

/-! The ordinary native reduction has exponentially many accepting masks on
satisfiable inputs, while each padding record reduces the clean flag's success
probability under a single fair preparation on all public sign slots. -/
namespace PhysicalPnp.VerifierMaskHornRepeat

open VerifierProjectionLine (Fiber)
open VerifierMaskSlotSuperposition (h born)
open VerifierMaskHornPadding (records block)

private theorem encoding (x : Word) :
    pad x=records ((List.replicate x.length ([]:Word)).map block)++x := by
  rw [pad_records,List.map_replicate]; rfl

theorem mass_pad (x : Word) : Nat.card (Fiber (pad x) true)≤6^x.length*Nat.card (Fiber x true) := by
  rw [encoding]
  simpa only [List.length_replicate] using
    VerifierMaskHornPaddingMass.records_upper (List.replicate x.length []) x

theorem slots_pad (x : Word) : h (pad x)=4*x.length+h x := by
  rw [encoding]
  simpa only [List.length_replicate] using
    VerifierMaskHornPaddingMass.records_slots (List.replicate x.length []) x

theorem born_pad (x : Word) : born (pad x)≤(3/8:ℝ)^x.length*born x := by
  rw [encoding]
  simpa only [List.length_replicate] using
    VerifierMaskHornPaddingMass.records_born (List.replicate x.length []) x

end PhysicalPnp.VerifierMaskHornRepeat
