import PhysicalPnp.VerifierMaskHornRepeatSAT
import PhysicalPnp.ProjectionPadding

/-! A fixed tautological header makes every seed long enough for an
eventual reader. Both the header and the subsequent per-bit padding are
native single-head word writers. Their composition preserves raw SAT for
every finite input word, including malformed ones. -/
namespace PhysicalPnp.VerifierMaskHornRepeat

def pastCutoff (N : ℕ) := pad ∘ ProjectionPadding.prepend N

theorem pastCutoff_writes (N : ℕ) : MachineReduction.Writes (pastCutoff N) := by
  have header : MachineReduction.Writes (ProjectionPadding.prepend N) :=
    TotalWitnessBit.writes_prepend (ProjectionPadding.header N)
  exact HistoryWriter.writes_comp header writes

theorem pastCutoff_length (N : ℕ) (x : Word) :
    (pastCutoff N x).length=15*(8+2*N+x.length) := by
  simp [pastCutoff,pad_length,ProjectionPadding.prepend]

theorem pastCutoff_answer (N : ℕ) (x : Word) :
    HistoryCNF.binarySATLanguage (pastCutoff N x)=HistoryCNF.binarySATLanguage x :=
  (answer _).trans (ProjectionPadding.sat_prepend N x)

/-- A single polynomial-time decision procedure correct on the padded image
of all sufficiently long seeds gives an ordinary polynomial SAT decider. -/
theorem eventual_reader (D : Language) (fast : InP D) (N : ℕ)
    (agrees : ∀x : Word,N≤x.length → D (pad x)=HistoryCNF.binarySATLanguage (pad x)) :
    PEqualsNP := by
  have same : D ∘ pastCutoff N=HistoryCNF.binarySATLanguage := by
    funext x
    have long : N≤(ProjectionPadding.prepend N x).length := by
      simp only [ProjectionPadding.prepend,List.length_append,ProjectionPadding.header_length]
      omega
    exact (agrees _ long).trans (pastCutoff_answer N x)
  apply HistoryWriter.Reduction.raw_sat_iff.mp
  rw [←same]
  exact MachineReduction.pullback _ (pastCutoff_writes N) fast

/-- If the classes separate, every polynomial reader is wrong on a padded
word with arbitrarily long unpadded seed. -/
theorem unbounded_errors (apart : ¬PEqualsNP) (D : Language) (fast : InP D) (N : ℕ) :
    ∃x : Word,N≤x.length ∧ D (pad x)≠HistoryCNF.binarySATLanguage (pad x) := by
  by_contra! agrees
  exact apart (eventual_reader D fast N agrees)

end PhysicalPnp.VerifierMaskHornRepeat
