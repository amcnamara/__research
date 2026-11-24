import PhysicalPnp.VerifierMaskFlagStability
import PhysicalPnp.VerifierMaskPolynomialRate
import PhysicalPnp.VerifierMaskHornRepeatEventual

/-! Replace all independently prepared verifier flags by zero on a native
image of ordinary SAT. The effect may depend arbitrarily on the entire
public file. Its decision on zero flags is the only computational
assumption in the final deterministic complexity equivalence. -/
namespace PhysicalPnp.VerifierMaskQuietReduction

open FixedSearchFingerprint (Effect)
open VerifierMaskFlagMeasurement (Transcript probability qubit quiet_distance constantVerdict constant_rate)
open VerifierMaskFlagDensity (matrix matrix_eq)
open VerifierMaskSlotSuperposition (born)
open VerifierMaskPhysicalWindow (Window)
open VerifierMaskHornRepeat (pad)

/-- The count and the choice of joint measurement can both use the public file. -/
structure Reader where
  copies : Word → ℕ
  effect : (y : Word) → Effect (Transcript (copies y))

noncomputable def Reader.actual (R : Reader) (y : Word) := probability (R.effect y) (matrix y)
noncomputable def Reader.blank (R : Reader) (y : Word) := probability (R.effect y) (qubit 0)
noncomputable def Reader.blankDecision (R : Reader) : Language := fun y => decide (1/2 < R.blank y)

def Reader.Reliable (R : Reader) (y : Word) : Prop :=
  (HistoryCNF.binarySATLanguage y = false → R.actual y ≤ 1/3) ∧
  (HistoryCNF.binarySATLanguage y = true → 2/3 ≤ R.actual y)

def Reader.PolynomialCopies (R : Reader) : Prop :=
  ∃ C d : ℕ, ∀ y : Word, R.copies y ≤ C*(y.length+1)^d

theorem distance (R : Reader) (y : Word) :
    |R.actual y - R.blank y| ≤ (R.copies y : ℝ) * born y := by
  rw [Reader.actual, Reader.blank, matrix_eq]
  exact quiet_distance (R.effect y) (born y) (VerifierMaskPhysicalWindow.physical_rate y)

theorem replace_flags (R : Reader) (y : Word) (correct : R.Reliable y)
    (small : (R.copies y : ℝ) * born y < 1/6) :
    R.blankDecision y = HistoryCNF.binarySATLanguage y := by
  obtain ⟨lo, hi⟩ := abs_lt.mp ((distance R y).trans_lt small)
  cases answer : HistoryCNF.binarySATLanguage y with
  | false =>
    have no := correct.1 answer
    have cut : ¬ 1/2 < R.blank y := by linarith
    exact decide_eq_false cut
  | true =>
    have yes := correct.2 answer
    have cut : 1/2 < R.blank y := by linarith
    exact decide_eq_true cut

/-- A completely unrestricted file-dependent joint effect has the right
verdict even with all flags replaced by zero on every sufficiently long
SAT reduction, provided it meets the original probability gap. -/
theorem eventually_blank (R : Reader) (budget : R.PolynomialCopies)
    (correct : ∀ y, Window y → R.Reliable y) :
    ∃ N : ℕ, ∀ x : Word, N ≤ x.length → R.blankDecision (pad x) = HistoryCNF.binarySATLanguage (pad x) := by
  obtain ⟨C, d, bounded⟩ := budget
  obtain ⟨N, small⟩ := VerifierMaskPhysicalWindow.eventual_perturbation C d
  exact ⟨N, fun x hx => replace_flags R (pad x) (correct _ (VerifierMaskPhysicalWindow.pad_window x))
    (small x hx _ (bounded _))⟩

theorem collapse (R : Reader) (budget : R.PolynomialCopies)
    (correct : ∀ y, Window y → R.Reliable y) (simulateBlank : InP R.blankDecision) : PEqualsNP := by
  obtain ⟨N, agrees⟩ := eventually_blank R budget correct
  exact VerifierMaskHornRepeat.eventual_reader R.blankDecision simulateBlank N agrees

private noncomputable def fromDecision (D : Language) : Reader where
  copies _ := 0
  effect y := constantVerdict 0 (D y)

private theorem blank_decision (D : Language) : (fromDecision D).blankDecision = D := by
  funext y
  change decide (1/2 < probability (constantVerdict 0 (D y)) (qubit 0)) = D y
  rw [constant_rate]
  cases D y <;> norm_num

/-- A uniform deterministic polynomial-time classifier of the blank
response suffices. The forward implication requires no efficient simulation
of the measurement on the actual verifier output. -/
theorem window_reader_iff : (∃ R : Reader, R.PolynomialCopies ∧
    (∀ y, Window y → R.Reliable y) ∧ InP R.blankDecision) ↔ PEqualsNP := by
  constructor
  · rintro ⟨R, budget, correct, blank⟩
    exact collapse R budget correct blank
  · intro equality
    let sat := HistoryCNF.binarySATLanguage
    refine ⟨fromDecision sat, ⟨0, 0, by simp [fromDecision]⟩, ?_, ?_⟩
    · intro y _
      have actual : (fromDecision sat).actual y = if sat y then 1 else 0 := by
        rw [Reader.actual, matrix_eq]
        exact constant_rate 0 (sat y) (born y)
      change (sat y = false → (fromDecision sat).actual y ≤ 1/3) ∧
        (sat y = true → 2/3 ≤ (fromDecision sat).actual y)
      rw [actual]
      cases sat y <;> norm_num
    · rw [blank_decision]
      exact HistoryWriter.Reduction.raw_sat_iff.mpr equality

end PhysicalPnp.VerifierMaskQuietReduction
