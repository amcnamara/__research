import PhysicalPnp.OracleEffective
import PhysicalPnp.OracleOrdinaryVerifier
import PhysicalPnp.OracleCoherentExperimentContinuity
import PhysicalPnp.OracleCoherentKnownAddress
import PhysicalPnp.ReversibleLineUniform

/-! The same finite observations fit two external memories. Implementing
all membership bits of either memory on a uniform reversible line would
settle the ordinary question in a specified direction. -/
namespace PhysicalPnp.PaddedOracle

open OraclePhysical
open ReversibleLine.Uniform (Recognizes)
open UniqueProbeTranscript (Tree)

structure Targets (a b : Memory) : Prop where
  represents : Represents a
  verified : Native.InNP b (language b)
  separated : ¬Native.InP b (language b)

theorem Targets.relative (h : Targets a b) : EqualClasses a ∧ ¬EqualClasses b :=
  ⟨equal_of_represents h.represents,fun eq => h.separated ((eq _).mpr h.verified)⟩

theorem Targets.ordinary (h : Targets a b) : (InP a → PEqualsNP) ∧ (InP b → ¬PEqualsNP) :=
  ⟨ordinary_transfer h.represents,OracleOrdinaryVerifier.excludes_equality h.separated⟩

theorem Targets.physical (h : Targets a b) :
    (Recognizes a → PEqualsNP) ∧ (Recognizes b → ¬PEqualsNP) :=
  ⟨fun ha => h.ordinary.1 ((ReversibleLine.Uniform.inP_iff a).mpr ha),
   fun hb => h.ordinary.2 ((ReversibleLine.Uniform.inP_iff b).mpr hb)⟩

/-- One of the two bit-membership functions defeats every candidate uniform
physical implementation on at least one ordinary input word. -/
theorem Targets.failure (h : Targets a b) :
    (∀ C : ReversibleLine.Uniform.Description, ∃ w : Word, C.verdict w ≠ a w) ∨
    (∀ C : ReversibleLine.Uniform.Description, ∃ w : Word, C.verdict w ≠ b w) := by
  rw [← ReversibleLine.Uniform.failure_iff,← ReversibleLine.Uniform.failure_iff]
  by_cases yes : PEqualsNP
  · exact Or.inr (fun implement => h.physical.2 implement yes)
  · exact Or.inl (fun implement => yes (h.physical.1 implement))

theorem Targets.tally_lower (h : Targets a b) : ¬InP (language b) := fun decider =>
  h.separated (ordinary_p b decider)

/-- A probe tailored to the already specified pair can give opposite
certain outputs at one address outside the shared prefix. -/
theorem Targets.distinguishing_address (h : Targets a b) (B : ℕ) (same : OracleCoherentExperiment.Agrees B a b) :
    ∃ w : Word, B < w.length ∧
      |QuantumSearchDecision.probability (OracleCoherentExperiment.knownDetector w)
         (OracleCoherentExperiment.run (OracleCoherentExperiment.knownReader w) a 1) -
       QuantumSearchDecision.probability (OracleCoherentExperiment.knownDetector w)
         (OracleCoherentExperiment.run (OracleCoherentExperiment.knownReader w) b 1)| = 1 :=
  OracleCoherentExperiment.known_pair a b B same (fun eq => h.relative.2 (eq ▸ h.relative.1))

/-- These two bit-level programs take the same finite data. No complexity
bound for either membership program is required for the implications. -/
theorem effective_targets (B : ℕ) (marks : List Word) :
    Targets (effective B marks) (OracleEffective.effective B marks) :=
  ⟨effective_represents B marks,(OracleEffective.separates B marks).1,(OracleEffective.separates B marks).2⟩

theorem targets_extending (base : Memory) (B : ℕ) :
    ∃ a b : Memory, OracleCoherentExperiment.Agrees B a base ∧ OracleCoherentExperiment.Agrees B b base ∧
      SparseAbove B b ∧ Targets a b := by
  let marks := prefixMarks B base
  exact ⟨effective B marks,OracleEffective.effective B marks,
    fun w short => (effective_keeps B marks w short).trans (prefix_contains B base w short),
    fun w short => (OracleEffective.prefix_read B marks w short).trans (prefix_contains B base w short),
    OracleEffective.sparseAbove B marks,effective_targets B marks⟩

/-- A single pair simultaneously matches the full record of the classical
experiments and approximates the final states of the coherent ones. All
external devices use the same initialization under each memory. -/
theorem joint_experiments {I : Type*} [Fintype I] (H : I → Type*) [∀i, NormedAddCommGroup (H i)]
    [∀i, InnerProductSpace ℂ (H i)] (p : ∀ i, OracleCoherentExperiment.Experiment (H i))
    (tests : List (Tree Word Bool)) (base : Memory) (ε : ℝ) (pos : 0 < ε) :
    ∃ a b : Memory, Targets a b ∧
      (∀ t ∈ tests, (t.trace a = t.trace base ∧ t.run a = t.run base) ∧
        (t.trace b = t.trace base ∧ t.run b = t.run base)) ∧
      ∀ i, ‖OracleCoherentExperiment.run (p i).reader a (p i).queries -
        OracleCoherentExperiment.run (p i).reader b (p i).queries‖ < ε := by
  classical
  choose B close using fun i => OracleCoherentExperiment.reader_cutoff (p i).reader base
    (p i).queries (ε/2) (by positivity)
  let bound := max (observedLength tests base) (Finset.univ.sup B)
  obtain ⟨a,b,left,right,_,targets⟩ := targets_extending base bound
  refine ⟨a,b,targets,fun t included => ⟨replay_finite tests base a
    (fun w short => left w (short.trans (le_max_left ..))) t included,replay_finite tests base b
    (fun w short => right w (short.trans (le_max_left ..))) t included⟩,?_⟩
  intro i
  have fits : B i ≤ bound := (Finset.le_sup (f:=B) (Finset.mem_univ i)).trans (le_max_right ..)
  have one := close i a (fun w short => left w (short.trans fits))
  have two := close i b (fun w short => right w (short.trans fits))
  have triangle := norm_sub_le_norm_sub_add_norm_sub (OracleCoherentExperiment.run (p i).reader a (p i).queries)
    (OracleCoherentExperiment.run (p i).reader base (p i).queries) (OracleCoherentExperiment.run (p i).reader b (p i).queries)
  rw [norm_sub_rev (OracleCoherentExperiment.run (p i).reader base _) (OracleCoherentExperiment.run (p i).reader b _)] at triangle
  linarith

end PhysicalPnp.PaddedOracle
