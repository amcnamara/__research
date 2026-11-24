import PhysicalPnp.VerifierMaskMatchedFlagsComparison

/-! A public observation may select the joint measurement on independent
flags. Specialize first to any observation and then to the finite control
of an actual tape head after a prescribed number of transitions. -/
namespace PhysicalPnp.VerifierMaskMatchedFlags

open FixedSearchFingerprint (Effect)
open VerifierMaskFlagDensity (matrix matrix_eq)
open VerifierMaskFlagMeasurement (Transcript probability fromResponse response probability_eq)
open private normalized from PhysicalPnp.VerifierMaskFlagOptimum

/-- For each value of the public observation, the detector may choose any
joint binary effect on all flags. One detector serves both files. -/
def GuidedBy {α : Type*} (n q : ℕ) (view : Word → α) : Prop :=
  ∃ measure : α → Effect (Transcript q),
    probability (measure (view (file n false))) (matrix (file n false)) ≤ 1/3 ∧
    2/3 ≤ probability (measure (view (file n true))) (matrix (file n true))

private noncomputable def declareBit (q : ℕ) (b : Bool) : Effect (Transcript q) :=
  fromResponse (fun _ => ⟨if b then 1 else 0, by cases b <;> simp⟩)

private theorem declareBit_rate (q : ℕ) (b : Bool) (x : Word) :
    probability (declareBit q b) (matrix x) = if b then 1 else 0 := by
  rw [matrix_eq]
  change probability _ (VerifierMaskFlagMeasurement.qubit (VerifierMaskSlotSuperposition.born x)) = _
  rw [probability_eq]
  cases b <;> simp [declareBit, response, fromResponse, normalized]

theorem guidedBy_iff {α : Type*} (n q : ℕ) (view : Word → α) :
    GuidedBy n q view ↔ view (file n false) ≠ view (file n true) ∨ FlagsDistinguish n q := by
  classical
  constructor
  · rintro ⟨measure, no, yes⟩
    by_cases same : view (file n false) = view (file n true)
    · exact Or.inr ⟨measure (view (file n true)), same ▸ no, yes⟩
    · exact Or.inl same
  · rintro (different | ⟨E, no, yes⟩)
    · refine ⟨fun seen => declareBit q (decide (seen = view (file n true))), ?_, ?_⟩
      · simp [different, declareBit_rate]
      · norm_num [declareBit_rate]
    · exact ⟨fun _ => E, no, yes⟩

/-- The head gets the public input, makes `t` ordinary transitions, and
then its finite control selects a joint measurement of `q` retained flags. -/
def HeadAndFlags (n t q : ℕ) : Prop :=
  ∃ M : Machine, GuidedBy n q (fun x => (M.run (M.initial x []) t).control)

theorem head_and_flags (n t q : ℕ) :
    HeadAndFlags n t q ↔ 162 + 58*n ≤ t ∨ FlagsDistinguish n q := by
  constructor
  · rintro ⟨M, guided⟩
    rcases (guidedBy_iff ..).1 guided with different | flags
    · left
      by_contra! early
      apply different
      simp only [file_split]
      apply LastSymbolControl.prefix_control
      rw [fileBefore_length]
      omega
    · exact Or.inr flags
  · rintro (time | flags)
    · obtain ⟨M, correct⟩ := (head_iff n t).2 time
      refine ⟨M, (guidedBy_iff ..).2 (Or.inl ?_)⟩
      simp only [correct]
      intro impossible
      cases impossible
    · exact ⟨VerifierMaskMatchedFlagsFastHead.machine, (guidedBy_iff ..).2 (Or.inr flags)⟩

/-- Exact feasibility with both channels available to the same observer. -/
theorem guided_frontier (n t q : ℕ) : HeadAndFlags n t q ↔
    162 + 58*n ≤ t ∨ (1-(3/16:ℝ)^(11+4*n)/4)^q ≤ 1/2 :=
  (head_and_flags n t q).trans (or_congr Iff.rfl (quantum_iff n q))

theorem guided_165 (t q : ℕ) : HeadAndFlags 0 t q ↔ 162 ≤ t ∨ 275341364 ≤ q := by
  simpa only [Nat.mul_zero, Nat.add_zero] using
    (head_and_flags 0 t q).trans (or_congr Iff.rfl (physical_threshold q))

/-- Giving away the whole visible prefix and unlimited processing of it
achieves the same frontier as the native head on this pair. -/
theorem prefix_and_flags (n t q : ℕ) :
    GuidedBy n q (List.take t) ↔ HeadAndFlags n t q := by
  rw [guidedBy_iff, head_and_flags]
  apply or_congr _ Iff.rfl
  constructor
  · intro different
    by_contra! early
    have short : t ≤ (fileBefore n).length := by rw [fileBefore_length]; omega
    exact different (by simp only [file_split, List.take_append_of_le_length short])
  · intro enough same
    let address := 14*(11+4*n)+(7+2*n)
    have inside : address < t := by dsimp [address]; omega
    have site := congrArg (fun w : Word => w[address]?) same
    simp only [List.getElem?_take_of_lt inside, address, file_at_sign] at site
    cases site

end PhysicalPnp.VerifierMaskMatchedFlags
