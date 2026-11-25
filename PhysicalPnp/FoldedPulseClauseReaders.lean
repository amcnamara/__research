import PhysicalPnp.FoldedPulseIntegral
import PhysicalPnp.ClauseCubeMassOverlapCount
import PhysicalPnp.ClauseDecisionMassReader
import PhysicalPnp.ClauseDecisionMassThreshold

/-! Reading the area by inspecting the originating clauses. The same
physical observable can be contracted symbolically, can have its positivity
read from a guard, or can encode an arbitrary raw decision in its magnitude. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula load)
open ClauseDecisionMass

noncomputable section

def rawArea (w : Word) : ℝ := area (load w).source

theorem contracted (w : Word) : rawArea w = (ClauseCubeMass.raw w : ℝ)/(2*4^(load w).names) := by
  rw [rawArea,area_eq,ClauseCubeMass.raw_count]

theorem guarded_area (F : Formula n) (tag : Bool) :
    rawArea (Family.file F tag) =
      if tag then (2^n+(models F:ℝ))/(2*4^(n+2)) else 0 := by
  rw [rawArea,area_eq,show models (load (Family.file F tag)).source = _ from Family.loaded_card F tag,
    (Family.loaded F tag).1]
  cases tag <;> simp [models,Fintype.card_subtype,ClauseSpectralCompleteness.modelCount]

theorem guarded_reader (F : Formula n) (tag : Bool) :
    (Family.reader.run (Family.reader.initial (Family.file F tag) []) 8).control = .halt true
      ↔ 0 < rawArea (Family.file F tag) :=
  (Family.native_verdict F tag).trans (raw_positive _).symm

/-- The area associated to half of all assignments at the same dimension. -/
def majorityLevel (n : ℕ) : ℝ := (2:ℝ)^n/(4*4^n)

theorem majority_iff (w : Word) :
    majorityLevel (load w).names < rawArea w ↔ ClauseDecisionMass.Threshold.Above w := by
  rw [majorityLevel,rawArea,area_eq]
  let n := (load w).names
  have reshape : (2:ℝ)^n/(4*4^n) = ((2:ℝ)^n/2)/(2*4^n) := by rw [div_div]; ring
  rw [reshape,div_lt_div_iff_of_pos_right (by positivity), div_lt_iff₀ (by norm_num : (0:ℝ) < 2)]
  change _ ↔ 2^n < 2*ClauseSpectralCompleteness.modelCount (load w).source
  rw [show models (load w).source = ClauseSpectralCompleteness.modelCount (load w).source by
    simp [models,Fintype.card_subtype,ClauseSpectralCompleteness.modelCount],mul_comm]
  exact_mod_cast Iff.rfl

theorem always_positive (w : Word) : 0 < rawArea (ClauseFrontierSemantic.reduce w) :=
  (raw_positive _).mpr (ClauseDecisionMass.Threshold.always_live w)

theorem encoded_verdict (w : Word) : let out := ClauseFrontierSemantic.reduce w
    majorityLevel (load out).names < rawArea out ↔ HistoryCNF.BinarySAT w :=
  (majority_iff _).trans (ClauseDecisionMass.Threshold.native_reduction w)

theorem majority_reader_iff :
    (∃ Q : Language, InP Q ∧ ∀ R, let w := ClauseFrontierSemantic.output R
      Q w = true ↔ majorityLevel (load w).names < rawArea w) ↔ PEqualsNP := by
  simpa only [majority_iff,ClauseDecisionMass.Threshold.Correct] using ClauseDecisionMass.Threshold.reader_iff

end
end PhysicalPnp.FoldedSAT.Pulse
