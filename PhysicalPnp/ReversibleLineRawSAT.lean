import PhysicalPnp.HistoryWriterReduction
import PhysicalPnp.ReversibleLineUniform

/-! A single physical language now suffices in both directions. The input
is the original binary SAT word and one finite device with one arithmetic
clock generates the reversible local circuit at every length. -/
namespace PhysicalPnp.ReversibleLine.Uniform

/-- One entire uniform line description decides all raw SAT words if and
only if ordinary polynomial-time verification collapses to decision. -/
theorem raw_sat_iff : Recognizes HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (inP_iff _).symm.trans HistoryWriter.Reduction.raw_sat_iff

/-- A counterexample for every proposed uniform reversible reader for
this fixed binary SAT language is equivalent to ordinary separation. -/
theorem raw_failure_iff : (∀ C : Description, ∃ x : Word, C.verdict x ≠ HistoryCNF.binarySATLanguage x) ↔
    ¬PEqualsNP := (failure_iff _).symm.trans (not_congr raw_sat_iff)

end PhysicalPnp.ReversibleLine.Uniform
