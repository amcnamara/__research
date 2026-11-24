import PhysicalPnp.VerifierMaskQuietReduction

/-! With polynomially many independent flags, replacing every flag by zero
on the native SAT image changes any collective acceptance probability by
less than every fixed inverse polynomial. A fixed prefix then transfers
every input to a constant-gap decision on the all-zero response. -/
namespace PhysicalPnp.VerifierMaskQuietReduction

open VerifierMaskHornRepeat (pad pastCutoff pastCutoff_writes pastCutoff_answer)
open VerifierMaskPhysicalWindow (Window)

/-- The bound is uniform over all words beyond one cutoff, even when
the public file determines the budget and the entire joint effect. -/
theorem negligible (R : Reader) (budget : R.PolynomialCopies) (B k : ℕ) (positive : 0 < B) :
    ∃ N : ℕ, ∀ x : Word, N ≤ x.length →
      |R.actual (pad x) - R.blank (pad x)| * (((pad x).length+1 : ℕ) : ℝ)^k < 1/(B:ℝ) := by
  obtain ⟨C, d, bounded⟩ := budget
  obtain ⟨N, small⟩ := VerifierMaskPhysicalWindow.eventual_error C (d+k) B positive
  refine ⟨N, fun x long => ?_⟩
  let y := pad x
  have fits : R.copies y * (y.length+1)^k ≤ C*(y.length+1)^(d+k) := by
    simpa only [pow_add, Nat.mul_assoc] using Nat.mul_le_mul_right ((y.length+1)^k) (bounded y)
  have cut := small x long _ fits
  change |R.actual y - R.blank y| * ((y.length+1 : ℕ) : ℝ)^k < _
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (distance R y) (by positivity))
  convert cut using 1
  push_cast
  ring

/-- One native polynomial transformation works on *all* words. Supplying
only zeros to the original measurement still leaves a gap around one half
after the public transformation, independent of the original word's size. -/
theorem native_blank_margin (R : Reader) (budget : R.PolynomialCopies)
    (works : ∀ x, R.Reliable (pad x)) :
    ∃ N : ℕ, MachineReduction.Writes (pastCutoff N) ∧ ∀ x : Word,
      (HistoryCNF.binarySATLanguage x = false → R.blank (pastCutoff N x) ≤ 5/12) ∧
      (HistoryCNF.binarySATLanguage x = true → 7/12 ≤ R.blank (pastCutoff N x)) := by
  obtain ⟨N, near⟩ := negligible R budget 12 0 (by decide)
  refine ⟨N, pastCutoff_writes N, fun x => ?_⟩
  let seed := ProjectionPadding.prepend N x
  have long : N ≤ seed.length := by
    simp only [seed, ProjectionPadding.prepend, List.length_append, ProjectionPadding.header_length]
    omega
  have close : |R.actual (pastCutoff N x) - R.blank (pastCutoff N x)| < 1/12 := by
    simpa only [pow_zero, mul_one] using near seed long
  have good : R.Reliable (pastCutoff N x) := works seed
  obtain ⟨lo, hi⟩ := abs_lt.mp close
  constructor
  · intro no
    have p := good.1 ((pastCutoff_answer N x).trans no)
    linarith
  · intro yes
    have p := good.2 ((pastCutoff_answer N x).trans yes)
    linarith

/-- A deterministic classifier may answer arbitrarily in the gap. Only
this public-input computation on the zero-flag experiment is timed. -/
def ReadsBlankGap (R : Reader) (D : Language) : Prop := ∀ y : Word,
  (R.blank y ≤ 5/12 → D y = false) ∧ (7/12 ≤ R.blank y → D y = true)

theorem gap_collapse (R : Reader) (budget : R.PolynomialCopies)
    (works : ∀ x, R.Reliable (pad x)) (D : Language) (fast : InP D) (readout : ReadsBlankGap R D) :
    PEqualsNP := by
  obtain ⟨N, writes, gap⟩ := native_blank_margin R budget works
  have correct : D ∘ pastCutoff N = HistoryCNF.binarySATLanguage := by
    funext x
    change D (pastCutoff N x) = _
    cases bit : HistoryCNF.binarySATLanguage x with
    | false => exact (readout _).1 ((gap x).1 bit)
    | true => exact (readout _).2 ((gap x).2 bit)
  apply HistoryWriter.Reduction.raw_sat_iff.mp
  rw [←correct]
  exact MachineReduction.pullback _ writes fast

theorem blankGap_iff : (∃ (R : Reader) (D : Language), R.PolynomialCopies ∧
    (∀ y, Window y → R.Reliable y) ∧ InP D ∧ ReadsBlankGap R D) ↔ PEqualsNP := by
  constructor
  · rintro ⟨R, D, budget, works, fast, readout⟩
    exact gap_collapse R budget (fun x => works _ (VerifierMaskPhysicalWindow.pad_window x)) D fast readout
  · intro equality
    obtain ⟨R, budget, works, fast⟩ := window_reader_iff.mpr equality
    refine ⟨R, R.blankDecision, budget, works, fast, fun y => ⟨?_, ?_⟩⟩
    · intro low
      exact decide_eq_false (by linarith : ¬ 1/2 < R.blank y)
    · intro high
      exact decide_eq_true (by linarith : 1/2 < R.blank y)

end PhysicalPnp.VerifierMaskQuietReduction
