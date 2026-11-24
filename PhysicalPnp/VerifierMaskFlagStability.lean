import PhysicalPnp.VerifierMaskFlagOptimum

/-! A collective binary measurement on independent retained verifier flags
can change its decision probability, relative to the quiet source, by at
most the probability of encountering a nonzero flag. Reading whether any
flag is set attains this bound. -/
namespace PhysicalPnp.VerifierMaskFlagMeasurement

open FixedSearchFingerprint (Effect)
open private normalized from PhysicalPnp.VerifierMaskFlagOptimum

/-- Both directions of the acceptance-probability change are bounded, for
any false-positive response on the all-zero record. -/
theorem quiet_distance_exact (E : Effect (Transcript q)) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    |probability E (qubit p)-probability E (qubit 0)|≤1-(1-p)^q := by
  obtain ⟨test,same⟩:=classical_equivalent E
  have bound:=WarmMeasurement.coupled_shots hp (show (0:ℝ)∈Set.Icc 0 1 by simp) hp.1 test
  simpa only [same,sub_zero] using bound

theorem hit_probability_le (q : ℕ) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    1-(1-p)^q≤(q:ℝ)*p := by
  have bound:=one_add_mul_sub_le_pow (a:=1-p) (by linarith only [hp.2]) q
  linarith only [bound]

theorem quiet_distance (E : Effect (Transcript q)) (p : ℝ) (hp : p∈Set.Icc (0:ℝ) 1) :
    |probability E (qubit p)-probability E (qubit 0)|≤(q:ℝ)*p :=
  (quiet_distance_exact E p hp).trans (hit_probability_le q p hp)

/-- One fixed effect attains the exact distance for every p, including
zero copies and the two deterministic one-copy states. -/
theorem quiet_distance_attained (q : ℕ) : ∃E : Effect (Transcript q),∀p∈Set.Icc (0:ℝ) 1,
    |probability E (qubit p)-probability E (qubit 0)|=1-(1-p)^q := by
  let z : Precision.Probability := ⟨0,by simp⟩
  refine ⟨fromResponse (chooseHit (q:=q) z),?_⟩
  intro p hp
  simp only [optimal_rate,z,sub_zero,mul_one,one_pow,sub_self]
  exact abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith only [hp.1])))

/-- An effect that emits its programmed verdict for every transcript, including
the sole transcript on zero flags. -/
noncomputable def constantVerdict (q : ℕ) (b : Bool) : Effect (Transcript q) :=
  fromResponse (fun _=>⟨if b then 1 else 0,by cases b <;> simp⟩)

theorem constant_rate (q : ℕ) (b : Bool) (p : ℝ) :
    probability (constantVerdict q b) (qubit p) = if b then 1 else 0 := by
  rw [probability_eq]
  cases b <;> simp [constantVerdict,response,fromResponse,normalized]

theorem constant_physical (q : ℕ) (b : Bool) (y : Word) :
    probability (constantVerdict q b) (VerifierMaskFlagDensity.matrix y) = if b then 1 else 0 := by
  rw [VerifierMaskFlagDensity.matrix_eq]
  exact constant_rate q b (VerifierMaskSlotSuperposition.born y)

end PhysicalPnp.VerifierMaskFlagMeasurement
