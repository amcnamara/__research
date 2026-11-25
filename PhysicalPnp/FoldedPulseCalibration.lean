import PhysicalPnp.FoldedPulsePowerMean
import PhysicalPnp.FoldedSATProbeFiles

/-! Calibration on matched raw files. The positive member has one model
and the negative member has none. This gives the exact tolerable error
when a reader receives only a single unrooted moment. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula)
open ProbeFiles (Signs)

noncomputable section

theorem file_models (s : Signs (n+1)) (yes : Bool) :
    models (RobustWitness.load (ProbeFiles.word s yes)).source = if yes then 1 else 0 := by
  classical
  rw [ProbeFiles.board]
  change models (ProbeFiles.formula s yes) = _
  rw [models,Fintype.card_subtype]
  cases yes <;> simp [ProbeFiles.eval_iff]
  have single : Finset.univ.filter (fun x => x=s) = {s} := by ext x; simp
  rw [single,Finset.card_singleton]

def fileMoment (w : Word) (p : ℕ) : ℝ :=
  ∫ x in (0:ℝ)..1, (value (RobustWitness.load w).source x)^p

theorem fileMoment_eq (s : Signs (n+1)) (yes : Bool) {p : ℕ} (hp : 0 < p) :
    fileMoment (ProbeFiles.word s yes) p =
      if yes then 1/(((p:ℝ)+1)*4^(n+1)) else 0 := by
  unfold fileMoment
  rw [moment _ p hp,file_models,ProbeFiles.names]
  cases yes <;> simp

def separates (low high ε : ℝ) : Prop :=
  ∃ read : ℝ → Bool,
    (∀ r, |r-low| ≤ ε → read r = false) ∧ (∀ r, |r-high| ≤ ε → read r = true)

theorem separates_iff {low high ε : ℝ} (ordered : low ≤ high) :
    separates low high ε ↔ 2*ε < high-low := by
  constructor
  · rintro ⟨read,no,yes⟩
    by_contra! overlap
    let mid := (low+high)/2
    have a := no mid (abs_le.mpr ⟨by dsimp [mid]; linarith,by dsimp [mid]; linarith⟩)
    have b := yes mid (abs_le.mpr ⟨by dsimp [mid]; linarith,by dsimp [mid]; linarith⟩)
    simp [a] at b
  · intro gap
    refine ⟨fun r => decide ((low+high)/2 < r),?_,?_⟩
    · intro r h
      exact decide_eq_false (by linarith [(abs_le.mp h).2])
    · intro r h
      exact decide_eq_true (by linarith [(abs_le.mp h).1])

theorem file_error_iff (s : Signs (n+1)) {p : ℕ} (hp : 0 < p) (ε : ℝ) :
    separates (fileMoment (ProbeFiles.word s false) p) (fileMoment (ProbeFiles.word s true) p) ε
      ↔ 2*ε < 1/(((p:ℝ)+1)*4^(n+1)) := by
  simp only [fileMoment_eq _ _ hp,Bool.false_eq_true,if_false,if_true]
  rw [separates_iff (by positivity),sub_zero]

/-- An area reading inside a strict half-spacing error identifies all
bits of the count at fixed dimension. -/
theorem count_identifiable (F G : Formula n) {r ε : ℝ} (precision : 2*ε < 1/(2*4^n))
    (first : |r-area F| ≤ ε) (second : |r-area G| ≤ ε) : models F = models G := by
  rw [area_eq] at first second
  have D : (0:ℝ) < 2*4^n := by positivity
  have close : |(models F:ℝ)/(2*4^n)-(models G:ℝ)/(2*4^n)| < 1/(2*4^n) := by
    have a := abs_le.mp first
    have b := abs_le.mp second
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  rw [←sub_div,abs_div,abs_of_pos D,div_lt_div_iff_of_pos_right D] at close
  obtain ⟨neg,pos⟩ := abs_lt.mp close
  have fg : (models F : ℝ) < (models G : ℝ)+1 := by linarith
  have gf : (models G : ℝ) < (models F : ℝ)+1 := by linarith
  have hfg : models F < models G+1 := by exact_mod_cast fg
  have hgf : models G < models F+1 := by exact_mod_cast gf
  omega

end
end PhysicalPnp.FoldedSAT.Pulse
