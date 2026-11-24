import PhysicalPnp.VerifierMaskMatchedFlagsFastHead
import PhysicalPnp.VerifierMaskMatchedFlagsNumeric

/-! Minimum resources for two experiments on the same pair of valid SAT
files. One observer reads the public tape. The other receives independent
verifier output flags and may measure them collectively. -/
namespace PhysicalPnp.VerifierMaskMatchedFlags

open FixedSearchFingerprint (Effect)
open VerifierMaskFlagMeasurement (Transcript probability)
open VerifierMaskFlagDensity (matrix)

/-- The public head has halted with the right verdict by `t` on each file. -/
def HeadDistinguishes (n t : ℕ) : Prop :=
  ∃ M : Machine, ∀ b : Bool, (M.run (M.initial (file n b) []) t).control = .halt b

/-- One effect on `q` retained flags attains both conditional error bounds. -/
def FlagsDistinguish (n q : ℕ) : Prop :=
  ∃ E : Effect (Transcript q), probability E (matrix (file n false)) ≤ 1/3 ∧
    2/3 ≤ probability E (matrix (file n true))

theorem head_iff (n t : ℕ) : HeadDistinguishes n t ↔ 162 + 58*n ≤ t := by
  have clock : VerifierMaskMatchedFlagsFastHead.clock n = 162 + 58*n := by
    unfold VerifierMaskMatchedFlagsFastHead.clock
    omega
  constructor
  · rintro ⟨M, correct⟩
    simpa only [clock, min_self] using
      VerifierMaskMatchedFlagsFastHead.optimal n M t t (correct false) (correct true)
  · intro enough
    refine ⟨VerifierMaskMatchedFlagsFastHead.machine, fun b => ?_⟩
    exact (VerifierMaskMatchedFlagsFastHead.first_halt n b t b).2 ⟨clock.symm ▸ enough, rfl⟩

/-- The minimum head time grows linearly while flag-measurement feasibility
is determined by the exact probability of seeing only zero flags. -/
theorem matched_readers (n t q : ℕ) :
    (HeadDistinguishes n t ∧ FlagsDistinguish n q) ↔
    162 + 58*n ≤ t ∧ (1-(3/16:ℝ)^(11+4*n)/4)^q ≤ 1/2 :=
  and_congr (head_iff n t) (quantum_iff n q)

/-- Exact optima for two different observations of the very same 165 bits. -/
theorem exact_165 (t q : ℕ) :
    (HeadDistinguishes 0 t ∧ FlagsDistinguish 0 q) ↔ 162 ≤ t ∧ 275341364 ≤ q := by
  simpa only [Nat.mul_zero, Nat.add_zero] using
    and_congr (head_iff 0 t) (physical_threshold q)

end PhysicalPnp.VerifierMaskMatchedFlags
