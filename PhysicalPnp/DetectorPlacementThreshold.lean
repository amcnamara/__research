import PhysicalPnp.DetectorPlacementAccuracy

/-! A source-wide accuracy promise in original binary file units. Only
the bit produced by thresholding the proposed real estimate is charged
as a native polynomial-time decision. -/
namespace PhysicalPnp.DetectorPlacement

noncomputable section

def Accurate (read : Word→ℝ) : Prop :=
  ∀ w p, SpectralRawFormula.parse w=some p →
    |read w-best p.formula| < 1/(8*(w.length:ℝ)+4)

def thresholdWord (read : Word→ℝ) (w : Word) : Bool :=
  match SpectralRawFormula.parse w with
  | none => false
  | some p => decide (1-1/(2*((padded p.formula).length:ℝ)) < read w)

theorem threshold_correct (read : Word→ℝ) (accurate : Accurate read) (w : Word) :
    thresholdWord read w=HistoryCNF.binarySATLanguage w := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]
  cases hp : SpectralRawFormula.parse w with
  | none => simp [thresholdWord,hp]
  | some p =>
    have M : (0:ℝ)<(padded p.formula).length := by exact_mod_cast List.length_pos_iff.mpr (padded_ne_nil _)
    have bound : ((padded p.formula).length:ℝ) ≤ 4*w.length+2 := by
      exact_mod_cast (raw_pulses w p hp).1
    have err := (accurate w p hp).trans_le (one_div_le_one_div_of_le (by positivity : 0<2*((padded p.formula).length:ℝ))
      (by linarith : 2*((padded p.formula).length:ℝ) ≤ 8*w.length+4))
    simpa [thresholdWord,hp] using estimate_decides p.formula (read w) err

def exactRead (w : Word) : ℝ :=
  match SpectralRawFormula.parse w with
  | none => 0
  | some p => best p.formula

theorem accurate_exact : Accurate exactRead := by
  intro w p hp
  simp only [exactRead,hp,sub_self,abs_zero]
  positivity

theorem accurate_native_iff :
    (∃ read : Word→ℝ, Accurate read ∧ InP (thresholdWord read)) ↔ PEqualsNP := by
  constructor
  · rintro ⟨read,yes,fast⟩
    rw [funext (threshold_correct read yes)] at fast
    exact HistoryWriter.Reduction.raw_sat_iff.mp fast
  · intro eq
    refine ⟨exactRead,accurate_exact,?_⟩
    rw [funext (threshold_correct _ accurate_exact)]
    exact HistoryWriter.Reduction.raw_sat_iff.mpr eq

end
end PhysicalPnp.DetectorPlacement
