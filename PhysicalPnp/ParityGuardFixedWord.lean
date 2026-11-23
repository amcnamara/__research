import PhysicalPnp.ClauseParityFixedInput
import PhysicalPnp.ClauseParityTrellis
import PhysicalPnp.ParityGuardProgramReadout

/-! A raw SAT file programs only one strength bit per mounted parity.
Every other parameter, including the bare-energy threshold, is a function
of the public file length. The minimum has an executable attaining state. -/

namespace PhysicalPnp.ParityGuardFixedWord

open ClauseParityFixedInput (board spinCount clauses board_width board_length)
open ParityGuardBinaryFormula (run)

abbrev Site (size : ℕ) := ParityGuardBinaryFormula.Board (spinCount size) (clauses size)
abbrev State (size : ℕ) := Fin (spinCount size+1)→Bool

def program (x : Word) : Site x.length→Bool := ParityGuardBinaryFormula.program (board x) (clauses x.length)
def cutoff (size : ℕ) := ParityGuardBinaryFormula.threshold (spinCount size) (clauses size)
def meter (size : ℕ) (bits : Site size→Bool) (v : State size) := run (spinCount size) (clauses size) bits v

theorem mounting_size (size : ℕ) :
    Fintype.card (Site size)≤576*(size+1)*(2*size+3)^3+288*(size+1)+1 := by
  apply (ParityGuardBinaryFormula.budget _ _).trans
  simp only [spinCount,clauses]
  apply le_of_eq
  ring

theorem at_cutoff (x : Word) (v : State x.length) :
    meter x.length (program x) v=cutoff x.length ↔ v 0=true ∧ (board x).eval (Fin.tail v)=true := by
  rw [meter,program,ParityGuardBinaryFormula.run_program]
  exact ParityGuardBinaryFormula.at_threshold_iff _ (board_width x) (board_length x).le v

theorem decision_iff (x : Word) :
    HistoryCNF.BinarySAT x ↔ ∃ v,meter x.length (program x) v=cutoff x.length := by
  rw [ClauseParityFixedInput.sat_iff]
  constructor
  · rintro ⟨a,h⟩
    exact ⟨Fin.cons true a,(at_cutoff x _).mpr (by simpa using h)⟩
  · rintro ⟨v,h⟩
    exact ⟨_,((at_cutoff x v).mp h).2⟩

def ground (x : Word) : ℤ :=
  let F := board x
  let installed := ParityGuardProgram.cache F
  let settings := ParityGuardProgram.fromCache installed (clauses x.length)
  let data := ClauseParityTrellis.minimizerVector F
  ParityGuardProgram.measure installed settings (Fin.cons true data.get)

theorem ground_reading (x : Word) : ground x=meter x.length (program x)
    (Fin.cons true (ClauseParityTrellis.minimizer (board x))) :=
  (ParityGuardProgram.measure_image _ (clauses x.length) _).trans
    (ParityGuardBinaryFormula.run_program _ _ _).symm

theorem ground_value (x : Word) : ground x=cutoff x.length+
    8*(EqualityChainCut.violations (board x) (ClauseParityTrellis.minimizer (board x)):ℤ) := by
  rw [ground_reading,meter,program,ParityGuardBinaryFormula.run_program]
  exact ParityGuardBinaryFormula.active _ (board_width x) (board_length x).le _

theorem ground_min (x : Word) (v : State x.length) : ground x≤meter x.length (program x) v := by
  let data := ClauseParityTrellis.minimizer (board x)
  have best := (ParityGuardBinaryFormula.minimum_iff _ (board_width x) (board_length x).le
    (Fin.cons true data)).mpr ⟨rfl,by simpa [data] using ClauseParityTrellis.minimum (board x)⟩
  simpa only [ground_reading,meter,program,ParityGuardBinaryFormula.run_program] using best v

theorem gap (x : Word) : (HistoryCNF.BinarySAT x → ground x=cutoff x.length) ∧
    (¬HistoryCNF.BinarySAT x → cutoff x.length+8≤ground x) := by
  rw [ClauseParityFixedInput.sat_iff,ground_value]
  constructor
  · rintro ⟨z,sat⟩
    have h := ClauseParityTrellis.minimum (board x) z
    rw [(EqualityChainCut.zero_violations ..).mpr sat] at h
    omega
  · intro no
    have pos : EqualityChainCut.violations (board x) (ClauseParityTrellis.minimizer (board x))≠0 :=
      fun h=>no ⟨_,(EqualityChainCut.zero_violations ..).mp h⟩
    omega

/-- Absolute error below four suffices for a reading of the ground energy.
The hypothesis explicitly charges the quality of the state and detector. -/
theorem read_ground (x : Word) (y : ℚ) (error : |y-(ground x:ℚ)|<4) :
    y<(cutoff x.length:ℚ)+4 ↔ HistoryCNF.BinarySAT x := by
  obtain ⟨lo,hi⟩ := abs_lt.mp error
  by_cases sat : HistoryCNF.BinarySAT x
  · rw [(gap x).1 sat] at hi
    exact iff_of_true (by linarith) sat
  · have apart : (cutoff x.length:ℚ)+8≤(ground x:ℚ) := by exact_mod_cast (gap x).2 sat
    exact iff_of_false (by linarith) sat

def decision (x : Word) : Bool := decide (ground x=cutoff x.length)

theorem raw_correct (x : Word) : decision x=HistoryCNF.binarySATLanguage x := by
  apply Bool.eq_iff_iff.mpr
  simp only [decision,decide_eq_true_eq,HistoryCNF.binarySATLanguage_correct]
  exact ⟨fun h=>by by_contra no; have gap' := (gap x).2 no; omega,(gap x).1⟩

/-- Clock membership is charged on the original verifier word, including
all compilation and all processing performed by a candidate native decider. -/
def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x=>
  decision (HistoryCNF.serialize (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)))

theorem p_equals_np_iff : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  have eq (V : Machine) (w t : Polynomial ℕ) : language V w t=ClauseParityVerifier.language V w t := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [language,ClauseParityVerifier.language,raw_correct,HistoryCNF.binarySATLanguage_correct,
      HistoryCNF.serialize_sat_iff,ClauseParityVerifier.ternary_correct]
  simpa only [eq] using ClauseParityVerifier.p_equals_np_iff

end PhysicalPnp.ParityGuardFixedWord
