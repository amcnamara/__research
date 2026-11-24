import PhysicalPnp.ClauseFrontierSemanticDecision
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Keep a single visible bit of a guarded public CNF. A visible setting
contributes weight one if it has any legal hidden completion. The resulting
two-state support projector has a constant gap even for a unique hidden
witness. Computing its high/low readout on the promised images is exactly
as hard as binary SAT. -/
namespace PhysicalPnp.ClauseFrontierSupportReadout

open Std.Sat
open ClauseFrontierSemantic
open BinarySATRaw (meaning)

def reachable (R : BinarySATRaw.Formula) (b : Bool) : Prop :=
  ∃ a, a 0 = b ∧ branch (board R) tag false a = true

theorem reachable_iff (R : BinarySATRaw.Formula) (b : Bool) :
    reachable R b ↔ b = true ∨ ∃ x, (meaning R).eval x = true := by
  constructor
  · rintro ⟨a,vis,ok⟩
    rw [branches,vis] at ok
    rcases (by simpa using ok : b=true ∨ (meaning R).eval (TotalWitnessBit.Guard.old a)=true) with h|h
    · exact Or.inl h
    · exact Or.inr ⟨_,h⟩
  · rintro (rfl|⟨x,yes⟩)
    · exact ⟨fun _ => true,rfl,both_live R false⟩
    · exact ⟨TotalWitnessBit.Guard.extend b x,TotalWitnessBit.Guard.extend_zero ..,
        by simp [branches,TotalWitnessBit.Guard.old_extend,yes]⟩

noncomputable def projector (R : BinarySATRaw.Formula) : Matrix Bool Bool ℚ := by
  classical
  exact Matrix.diagonal (fun b => if reachable R b then 1 else 0)

theorem idempotent (R : BinarySATRaw.Formula) : projector R * projector R = projector R := by
  classical
  simp only [projector,Matrix.diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext b
  by_cases h : reachable R b <;> simp [h]

theorem symmetric (R : BinarySATRaw.Formula) : (projector R).transpose = projector R := Matrix.diagonal_transpose _

/-- Expectation in the uniform distribution on the two visible states. -/
noncomputable def response (R : BinarySATRaw.Formula) : ℚ := (projector R).trace/2

theorem response_eq (R : BinarySATRaw.Formula) :
    response R = (if HistoryCNF.binarySATLanguage (BinarySATRaw.code R) then 1 else 1/2) := by
  classical
  have src : HistoryCNF.binarySATLanguage (BinarySATRaw.code R) = true ↔ ∃ x, (meaning R).eval x=true := by
    rw [HistoryCNF.binarySATLanguage_correct,HistoryCNF.BinarySAT,BinarySATRaw.parse_code]
    simp
  by_cases yes : ∃ x, (meaning R).eval x = true
  · simp [response,projector,Matrix.trace_diagonal,Fintype.sum_bool,reachable_iff,yes,src.mpr yes]
  · have rejected := Bool.eq_false_iff.mpr (fun h => yes (src.mp h))
    norm_num [response,projector,Matrix.trace_diagonal,Fintype.sum_bool,reachable_iff,yes,rejected]

theorem low_iff (R : BinarySATRaw.Formula) :
    response R = 1/2 ↔ future R false = future R true := by
  rw [response_eq,future_eq_iff]
  have src : HistoryCNF.binarySATLanguage (BinarySATRaw.code R) = true ↔ ∃ x, (meaning R).eval x=true := by
    rw [HistoryCNF.binarySATLanguage_correct,HistoryCNF.BinarySAT,BinarySATRaw.parse_code]
    simp
  rw [←src]
  cases HistoryCNF.binarySATLanguage (BinarySATRaw.code R) <;> norm_num

def Accurate (read : Word → ℚ) : Prop := ∀ R, |read (output R) - response R| < 1/4
def high (read : Word → ℚ) : Language := fun w => decide (3/4 < read w)

theorem threshold_correct (read : Word → ℚ) (close : Accurate read) : Correct (OptimalCertificates.complement (high read)) := by
  intro R
  rw [←low_iff]
  have approx := abs_lt.mp (close R)
  change (!(decide (3/4 < read (output R))))=true ↔ _
  cases h : HistoryCNF.binarySATLanguage (BinarySATRaw.code R)
  · have val : response R = 1/2 := by simp [response_eq,h]
    rw [val] at approx ⊢
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,not_lt,true_iff,iff_true]
    linarith
  · have val : response R = 1 := by simp [response_eq,h]
    rw [val] at approx ⊢
    have greater : (3/4 : ℚ) < read (output R) := by linarith
    norm_num [greater]

/-- The uniform complexity hypothesis is only about the one threshold bit.
It imposes no conditions on readouts outside the writer's images. -/
theorem accurate_p_iff :
    (∃ read : Word → ℚ, Accurate read ∧ InP (high read)) ↔ PEqualsNP := by
  constructor
  · rintro ⟨read,close,poly⟩
    exact p_iff.mp ⟨_,OptimalCertificates.p_complement poly,threshold_correct read close⟩
  · intro collapse
    obtain ⟨Q,poly,correct⟩ := p_iff.mpr collapse
    let read (w : Word) : ℚ := if Q w then 1/2 else 1
    have exactRead (R) : read (output R) = response R := by
      have iff := (correct R).trans (low_iff R).symm
      cases h : Q (output R) with
      | true => simpa [read,h] using (iff.mp h).symm
      | false =>
        have no : response R ≠ 1/2 := fun eq => Bool.noConfusion (h.symm.trans (iff.mpr eq))
        cases b : HistoryCNF.binarySATLanguage (BinarySATRaw.code R) <;> simp_all [read,response_eq]
    refine ⟨read,fun R => by rw [exactRead]; norm_num,?_⟩
    have language : high read = OptimalCertificates.complement Q := by
      funext w
      cases h : Q w <;> norm_num [high,read,OptimalCertificates.complement,h]
    exact language ▸ OptimalCertificates.p_complement poly

theorem midpoint : |(3/4 : ℚ)-1/2|=1/4 ∧ |(3/4 : ℚ)-1|=1/4 := by norm_num

end PhysicalPnp.ClauseFrontierSupportReadout
