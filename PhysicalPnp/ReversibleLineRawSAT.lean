import PhysicalPnp.HistoryWriterLongInputs
import PhysicalPnp.FiniteObservation
import PhysicalPnp.ReversibleLineUniform

/-! A single physical language now suffices in both directions. The input
is the original binary SAT word and one finite device with one arithmetic
clock generates the reversible local circuit at every length. -/
namespace PhysicalPnp.ReversibleLine.Uniform

/-- One entire uniform line description decides all raw SAT words if and
only if ordinary polynomial-time verification collapses to decision. -/
theorem raw_sat_iff : Recognizes HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (inP_iff _).symm.trans HistoryWriter.Reduction.raw_sat_iff

/-- A counterexample for every proposed uniform reversible reader for
this fixed binary SAT language is equivalent to ordinary separation. -/
theorem raw_failure_iff : (∀ C : Description, ∃ x : Word, C.verdict x ≠ HistoryCNF.binarySATLanguage x) ↔
    ¬PEqualsNP := (failure_iff _).symm.trans (not_congr raw_sat_iff)

/-- A device that works on every sufficiently long *well-formed* file
already decides each NP language after uniform native preprocessing. -/
theorem equality_of_long_files (C : Description) (B : ℕ) (correct : ∀ y : Word,
    B < y.length → (HistoryCNF.parse y).isSome → C.verdict y = HistoryCNF.binarySATLanguage y) : PEqualsNP := by
  have machine : InP C.verdict := (inP_iff _).mpr ((recognizes_iff_exact _).mpr ⟨C,fun _ => rfl⟩)
  intro L
  refine ⟨p_subset_np,fun np => ?_⟩
  obtain ⟨f,written,spec⟩ := HistoryWriter.Reduction.long_many_one np B
  have eq : L = C.verdict ∘ f := funext (fun x =>
    (spec x).2.2.trans (correct (f x) (spec x).1 (spec x).2.1).symm)
  rw [eq]
  exact MachineReduction.pullback f written machine

theorem unbounded_failure_iff : ¬PEqualsNP ↔ ∀ (C : Description) (B : ℕ),
    ∃ y : Word, B < y.length ∧ (HistoryCNF.parse y).isSome ∧ C.verdict y ≠ HistoryCNF.binarySATLanguage y := by
  classical
  constructor
  · intro separate C B
    by_contra! every
    exact separate (equality_of_long_files C B every)
  · intro failures equality
    obtain ⟨C,works⟩ := (recognizes_iff_exact _).mp (raw_sat_iff.mpr equality)
    obtain ⟨y,_,_,wrong⟩ := failures C 0
    exact wrong (works y)

/-- Every bounded benchmark can also be matched by a single finite local
device. The device may depend on the benchmark cutoff. -/
theorem matches_cutoff (B : ℕ) : ∃ C : Description, ∀ y : Word, y.length ≤ B →
    C.verdict y = HistoryCNF.binarySATLanguage y := by
  obtain ⟨C,works⟩ := (recognizes_iff_exact _).mp ((inP_iff _).mp
    (FiniteObservation.truncated_inP HistoryCNF.binarySATLanguage B))
  exact ⟨C,fun y short => (works y).trans (if_pos short)⟩

end PhysicalPnp.ReversibleLine.Uniform
