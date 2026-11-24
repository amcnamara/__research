import PhysicalPnp.PairHiddenQuantumCold
import PhysicalPnp.ClauseRepairRaw

/-! A global graph-basis measurement supplies a label on the padded
physical sites. Validate and translate that particular label all the
way back to the original numeric variables in the raw input. -/

namespace PhysicalPnp.PairHiddenQuantumWitness

open PairHiddenQuantumCold (Labels blocks cost cold outcome success)
open ClauseParityFixedInput (board models)
open SpectralRawSearch (Result)

def extract (w : Word) (m : Labels (blocks w)) : Fin (ClauseParityFixedInput.spinCount w.length)→Bool :=
  fun i=>let site := PairQuantumRawLayout.place _ i; m site.1 site.2

theorem zero_iff (w : Word) (m : Labels (blocks w)) : cost w m=0 ↔ (board w).eval (extract w m)=true := by
  rw [cost,HotReadout.violations_zero,PairQuantumRawLayout.formula,Std.Sat.CNF.eval_relabel]
  rfl

def check (w : Word) (m : Labels (blocks w)) : Option Result :=
  match parsed : SpectralRawFormula.parse w with
  | none=>none
  | some p=>
    if good : (board w).eval (extract w m)=true then
      some ⟨p,((models w p parsed) ⟨extract w m,good⟩).val⟩
    else none

theorem certificate (w : Word) (m : Labels (blocks w)) (r : Result) (hit : check w m=some r) :
    (∃F : Std.Sat.CNF ℕ,HistoryCNF.parse w=some F ∧ F.eval r.raw=true) ∧
    IsingImprovement.weight r.input.formula (EqualityChainCut.candidate r.input.formula r.assignment)= -2 := by
  unfold check at hit
  split at hit
  · contradiction
  · rename_i p parsed
    split at hit
    · rename_i good
      cases hit
      exact ClauseRepairRaw.verified_result _ _ parsed ((models w p parsed) ⟨_,good⟩).prop
    · contradiction

theorem returns (w : Word) (m : Labels (blocks w)) : (check w m).isSome=true ↔ cost w m=0 := by
  rw [zero_iff]
  unfold check
  split
  · rename_i parsed
    simp only [Option.isSome_none,Bool.false_eq_true,false_iff]
    intro good
    have sat := (ClauseParityFixedInput.sat_iff w).mpr ⟨_,good⟩
    obtain ⟨p,h,_⟩ := (SpectralRawFormula.parse_sat w).mp sat
    simp [parsed] at h
  · split <;> simp_all

def checkedSuccess (w : Word) (q : ℚ) := ∑m,if (check w m).isSome then outcome (cost w) q m else 0

theorem checked_eq (w : Word) (q : ℚ) : checkedSuccess w q=success (cost w) q := by
  simp only [checkedSuccess,success,returns]

theorem rates (w : Word) :
    (HistoryCNF.BinarySAT w → 4/5≤checkedSuccess w (cold (blocks w))) ∧
    (¬HistoryCNF.BinarySAT w → checkedSuccess w (cold (blocks w))=0) := by
  rw [checked_eq]
  exact PairHiddenQuantumCold.witness_probability w

end PhysicalPnp.PairHiddenQuantumWitness
