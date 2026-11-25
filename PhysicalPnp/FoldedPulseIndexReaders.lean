import PhysicalPnp.FoldedPulseIndex
import PhysicalPnp.FoldedPulseClauseReaders

/-! Reading the first low-energy direction and reading a larger
dimension can have different costs on the same public input family. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (load)
open IntervalVariationalIndex (dimension)

noncomputable section

def indexQuery (w : Word) (d : ℕ) :=
  dimension d (value (load w).source) (dispersion (load w).names) (1/2)

theorem symbolic_index (w : Word) (d : ℕ) :
    indexQuery w d ↔ d ≤ ClauseCubeMass.raw w := by
  rw [indexQuery,index_exact,ClauseCubeMass.raw_count]

def majorityDimension (w : Word) := 2^(load w).names / 2+1

theorem index_majority (w : Word) :
    indexQuery w (majorityDimension w) ↔ ClauseDecisionMass.Threshold.Above w := by
  rw [indexQuery,index_exact,majorityDimension,ClauseDecisionMass.Threshold.Above]
  rw [show models (load w).source = ClauseSpectralCompleteness.modelCount (load w).source by
    simp [models,ClauseSpectralCompleteness.modelCount,Fintype.card_subtype]]
  omega

theorem always_one (w : Word) : indexQuery (ClauseFrontierSemantic.reduce w) 1 := by
  rw [indexQuery,index_exact]
  exact (models_pos _).mpr ((RobustWitness.load_sat _).mpr (ClauseDecisionMass.Threshold.always_live w))

theorem majority_native (w : Word) : let out := ClauseFrontierSemantic.reduce w
    indexQuery out (majorityDimension out) ↔ HistoryCNF.BinarySAT w :=
  (index_majority _).trans (ClauseDecisionMass.Threshold.native_reduction w)

theorem index_reader_iff : (∃ Q : Language, InP Q ∧ ∀ R, let w := ClauseFrontierSemantic.output R
    Q w = true ↔ indexQuery w (majorityDimension w)) ↔ PEqualsNP := by
  simpa only [index_majority,ClauseDecisionMass.Threshold.Correct] using ClauseDecisionMass.Threshold.reader_iff

end
end PhysicalPnp.FoldedSAT.Pulse
