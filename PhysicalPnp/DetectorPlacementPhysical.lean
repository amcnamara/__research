import PhysicalPnp.DetectorPlacementSource
import PhysicalPnp.DetectorPlacementMeasurement

/-! The optimizer may choose any joint measurement on the installed sites.
Every source has a perfect design. Removing one site from the unconditional
budget is equivalent to SAT on the given physical source description. -/
namespace PhysicalPnp.DetectorPlacement

open Std.Sat DetectorPlacementMeasurement

def Perfect (F : CNF (Fin n)) (S : Pattern n) : Prop :=
  ∃ E, reference S E=0 ∧ excited (padded F) S E=1

theorem perfect_hits (F : CNF (Fin n)) (S : Pattern n) : Perfect F S ↔ Hits (patterns F) S :=
  (perfect_born_iff (padded F) S (padded_ne_nil F)).trans (hit_padded F S)

theorem perfect_optimum (F : CNF (Fin n)) :
    IsLeast {k : ℕ | ∃ S : Pattern n,S.card≤k ∧ Perfect F S}
      (if ∃ x,F.eval x=true then n+1 else n+2) := by
  simp only [perfect_hits]
  exact optimum F

theorem perfect_iff_sat (F : CNF (Fin n)) :
    (∃ S : Pattern n,S.card≤n+1 ∧ Perfect F S) ↔ ∃ x,F.eval x=true := by
  simpa only [perfect_hits] using design_iff F

/-- Being above the best value attainable after missing a single uniformly
addressed pulse already forces a perfect sensor layout. -/
theorem robust (F : CNF (Fin n)) (S : Pattern n) :
    (∃ E,1-1/((padded F).length : ℝ)<gap (padded F) S E) ↔ Perfect F S := by
  have M : (0 : ℝ)<(padded F).length := by
    exact_mod_cast List.length_pos_iff.mpr (padded_ne_nil F)
  rw [perfect_hits,←hit_padded]
  change _ ↔ ∀ p ∈ padded F,(p ∩ S).Nonempty
  rw [←missed_zero_iff]
  constructor
  · rintro ⟨E,threshold⟩
    by_contra missing
    have one : (1 : ℝ) ≤ missed (padded F) S := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr missing
    have delta := div_le_div_of_nonneg_right one M.le
    have bounded := gap_le (padded F) S (padded_ne_nil F) E
    linarith
  · intro zero
    refine ⟨anyLit S,?_⟩
    rw [optimal_gap _ _ (padded_ne_nil F),zero,Nat.cast_zero,zero_div,sub_zero]
    linarith [one_div_pos.mpr M]

theorem no_margin (F : CNF (Fin n)) (no : ¬∃ x,F.eval x=true) (S : Pattern n) (cap : S.card≤n+1)
    (E : FixedSearchFingerprint.Effect (Observation S)) :
    gap (padded F) S E ≤ 1 - 1/((padded F).length : ℝ) := by
  apply le_of_not_gt
  intro greater
  exact no ((perfect_iff_sat F).mp ⟨S,cap,(robust F S).mp ⟨E,greater⟩⟩)

theorem file_margin (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p) :
    (1:ℝ)/(4*w.length+2) ≤ 1/((padded p.formula).length : ℝ) := by
  have b := (raw_pulses w p parsed).1
  have pos : (0 : ℝ)<(padded p.formula).length := by
    exact_mod_cast List.length_pos_iff.mpr (padded_ne_nil _)
  exact one_div_le_one_div_of_le pos (by exact_mod_cast b)

theorem original_mask (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (S : Pattern p.names.length) (cap : S.card≤p.names.length+1) (works : Perfect p.formula S) :
    BinarySATVerifier.accepts w (TourSwitchClauseRouter.nativeMask w p (value S))=true :=
  TourSwitchClauseRouter.checked_mask w p parsed (value S)
    ((TourSwitchClauseRouter.inspect_iff ..).mpr ((rigid _ S cap ((perfect_hits _ S).mp works)).2))

noncomputable def designWord (w : Word) : Bool := by
  classical
  exact match SpectralRawFormula.parse w with
    | none => false
    | some p => decide (∃ S : Pattern p.names.length, S.card≤p.names.length+1 ∧ Perfect p.formula S)

theorem designWord_eq (w : Word) : designWord w=decides w := by
  classical
  apply Bool.eq_iff_iff.mpr
  cases h : SpectralRawFormula.parse w <;> simp [designWord,decides,h,perfect_iff_sat,exists_iff]

/-- The machine receives the binary source description. It decides whether a
perfect one-copy measurement exists within the smaller site budget. -/
theorem physical_native : InP designWord ↔ PEqualsNP := by
  rw [funext designWord_eq]
  exact native_iff

end PhysicalPnp.DetectorPlacement
