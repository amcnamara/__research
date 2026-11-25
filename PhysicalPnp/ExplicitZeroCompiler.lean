import PhysicalPnp.ExplicitZeroTape
import PhysicalPnp.NativeVerdictWord

/-! Exact native criterion for decision-preserving mesh construction on
unrestricted input. In the converse direction a decider can write one
flag with a bounded cleanup and a return to the ordinary tape origin. -/
namespace PhysicalPnp.ExplicitZeroTape

def single (w : Word) : Word := [HistoryCNF.binarySATLanguage w]

/-- A one-bit description always exists. This statement carries no bound
on the work of computing that bit from the raw file. -/
theorem single_geometry : (∀ w, (single w).length = 1) ∧ Faithful single := by
  refine ⟨fun _ => rfl, (faithful_iff _).mpr ?_⟩
  intro w
  simp [read, single]

theorem one_flag (equal : PEqualsNP) :
    MachineReduction.Writes (fun w => [HistoryCNF.binarySATLanguage w]) ∧
    Faithful (fun w => [HistoryCNF.binarySATLanguage w]) := by
  exact ⟨NativeVerdictWord.writes _ (HistoryWriter.Reduction.raw_sat_iff.mpr equal), single_geometry.2⟩

theorem single_writer_iff : MachineReduction.Writes single ↔ PEqualsNP :=
  ⟨fun writer => compiler_solves single writer single_geometry.2, fun equal => (one_flag equal).1⟩

theorem compiler_iff :
    (∃ compile : Word → Word, MachineReduction.Writes compile ∧ Faithful compile) ↔ PEqualsNP := by
  constructor
  · rintro ⟨compile, writer, correct⟩
    exact compiler_solves compile writer correct
  · intro equal
    exact ⟨_,one_flag equal⟩

theorem separation_iff : ¬ PEqualsNP ↔
    ∀ compile : Word → Word, MachineReduction.Writes compile →
      ∃ w, read (compile w) ≠ HistoryCNF.binarySATLanguage w := by
  classical
  rw [←compiler_iff]
  simp only [not_exists, not_and, faithful_iff, Classical.not_forall]

end PhysicalPnp.ExplicitZeroTape
