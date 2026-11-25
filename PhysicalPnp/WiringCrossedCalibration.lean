import PhysicalPnp.WiringCrossedControls
import PhysicalPnp.SharingCircleSize

/-! The exact measured curve on the original crossed pair. The count
modulo five and the matched raw length coincide on opposite verdicts. -/
namespace PhysicalPnp.WiringCrossed.Controls

open SharingCircle WiringCurve

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

abbrev single (π : Order 12) : Program 1 := fun _=>π

private theorem single_channels (π : Order 12) (b : Bool) : channel (single π) b=unit (count π b) := by
  simp [single,channel]

private theorem fixed (π : Order 12) (lo hi : ℕ) (ok : (count π false,count π true)=(lo,hi)) :
    coefficient (single π)=(unit lo)^2-2*(unit hi)^2 := by
  rw [coefficient,single_channels,single_channels,show count π false=lo from congrArg Prod.fst ok,
    show count π true=hi from congrArg Prod.snd ok]

private theorem fixed_count (π : Order 12) (lo hi : ℕ)
    (ok : (count π false,count π true)=(lo,hi)) :
    Fintype.card (Full (rot _) (wires (single π)))=(lo+hi)*256 := by
  rw [model_count _ (by decide)]
  simp only [single,Fin.prod_univ_one,show count π false=lo from congrArg Prod.fst ok,
    show count π true=hi from congrArg Prod.snd ok]
  rfl

private theorem unit_four : unit 4=4 := by rw [unit]; decide
private theorem unit_one : unit 1=1 := by rw [unit]; decide
private theorem unit_z : unit 0=0 := (unit_zero 0).mpr rfl

theorem calibration :
    (file (single positive)).length=(file (single negative)).length ∧
    Fintype.card (Full (rot _) (wires (single positive)))=1280 ∧
    Fintype.card (Full (rot _) (wires (single negative)))=0 ∧
    Five.trace (coefficient (single positive)) = -3 ∧ Five.trace (coefficient (single negative))=0 := by
  refine ⟨same_length ..,?_,?_,?_,?_⟩
  · exact fixed_count _ 4 1 transfers.1
  · exact fixed_count _ 0 0 transfers.2.1
  · rw [fixed _ 4 1 transfers.1,unit_four,unit_one]; decide +kernel
  · rw [fixed _ 0 0 transfers.2.1,unit_z]; decide +kernel

theorem paired_coefficient (s : Fin k→Bool) : coefficient (paired s)=4 := by
  simp only [coefficient,channel,fun i=>(paired_counts s i).1,fun i=>(paired_counts s i).2,unit_four,unit_one,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,one_pow,mul_one]
  rw [←pow_mul,pow_mul',show (4:Five.Scalar)^2=1 by decide,one_pow]
  decide

end PhysicalPnp.WiringCrossed.Controls
