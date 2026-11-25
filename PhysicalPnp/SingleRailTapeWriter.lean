import PhysicalPnp.RingTapeColumnsLayout
import PhysicalPnp.RingTapeColumnsMachine
import PhysicalPnp.RingTapeRelabelSource
import PhysicalPnp.RingTapeScheduleNative
import PhysicalPnp.SingleRailSpinDecision

/-! One ordinary finite single-head machine, with a polynomial clock common
to all input lengths, writes the original numerical ring file. Its output
is a fresh input tape at head position zero. A polynomial-time decider
correct on mounted compiler outputs would therefore decide SAT in P. -/
namespace PhysicalPnp.SingleRailSAT
open HistoryWriter

def tapeFile : Word→Word := RingTapeSchedule.output ∘ (RingTapeColumns.write ∘ RingTapeTriples.raw)

theorem tapeFile_eq (w : Word) : tapeFile w=file w := by
  let F := RingTapeTriples.rows (WiringSATTriples.source w).formula
  have input : RingTapeTriples.raw w=RingTape.keys (F.flatMap SharingCircle.Triple.sites) :=
    RingTapeRelabel.scheduler_input w
  simp only [tapeFile,Function.comp_apply,input,RingTapeColumns.write_fields]
  have table : RingTapeColumns.table F=RingTapeSchedule.input
      (WiringTripleRouting.rail F) (WiringTripleRouting.copy F) (RingTapeColumns.order F) :=
    RingTapeColumns.layout F
  rw [table,RingTapeSchedule.output_input _ _ _ (RingTapeColumns.order_perm F)]
  exact RingTapeRelabel.ring_file w

theorem tapeFile_writes : MachineReduction.Writes tapeFile := by
  unfold tapeFile
  have front := HistoryWriter.writes_comp (f:=RingTapeTriples.raw) (g:=RingTapeColumns.write)
    RingTapeTriples.raw_writes RingTapeColumns.writes
  exact HistoryWriter.writes_comp (f:=RingTapeColumns.write ∘ RingTapeTriples.raw)
    (g:=RingTapeSchedule.output) front RingTapeSchedule.writes

theorem file_writes : MachineReduction.Writes file := by
  rw [←funext tapeFile_eq]
  exact tapeFile_writes

theorem mounted_iff : (∃ D : Language, InP D ∧
    ∀w,D (file w)=true ↔ HistoryCNF.BinarySAT (file w)) ↔ PEqualsNP := by
  constructor
  · rintro ⟨D,fast,works⟩
    exact from_image_solver D file_writes fast works
  · intro eqn
    exact ⟨HistoryCNF.binarySATLanguage,HistoryWriter.Reduction.raw_sat_iff.mpr eqn,
      fun w=>HistoryCNF.binarySATLanguage_correct _⟩

theorem mounted_energy_iff : (∃ D : Language, InP D ∧
    ∀w,D (file w)=true ↔ 3*Spin.minimum w=(stations w:ℤ)) ↔ PEqualsNP := by
  have threshold (w : Word) : (3*Spin.minimum w=(stations w:ℤ)) ↔ HistoryCNF.BinarySAT (file w) := by
    have h := Bool.eq_iff_iff.mp (Spin.decision_correct w)
    rw [Spin.decision,decide_eq_true_eq,HistoryCNF.binarySATLanguage_correct] at h
    exact h.trans (file_iff w).symm
  simpa only [threshold] using mounted_iff

end PhysicalPnp.SingleRailSAT
