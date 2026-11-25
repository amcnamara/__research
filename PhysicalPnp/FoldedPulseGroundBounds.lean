import PhysicalPnp.FoldedPulseCalibration
import PhysicalPnp.IntervalVariationalEnergy

/-! At fixed kinetic coefficient the variational minimum is negative
exactly on satisfiable inputs. A singleton's energy shift also gives
a necessary scaling of the coefficient for any fixed threshold. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula)
open IntervalVariationalEnergy (ground)

noncomputable section

def level (F : Formula n) (κ : ℝ) := ground κ (value F)

theorem level_bounds (F : Formula n) {κ : ℝ} (positive : 0 < κ) :
    -area F-(area F)^2/κ ≤ level F κ ∧ level F κ ≤ -area F :=
  IntervalVariationalEnergy.area_bounds positive (continuous_value F).continuousOn
    (fun x _ => (bounds F x).1)

theorem level_empty (F : Formula n) (empty : ¬∃ s, F.eval s = true) {κ : ℝ} (hκ : 0 < κ) :
    level F κ = 0 := by
  have count : models F = 0 := Nat.eq_zero_of_not_pos (fun p => empty ((models_pos F).mp p))
  have no : area F = 0 := by simp [area_eq,count]
  have h := level_bounds F hκ
  exact le_antisymm (by simpa [no] using h.2) (by simpa [no] using h.1)

theorem level_negative (F : Formula n) {κ : ℝ} (hκ : 0 < κ) :
    level F κ < 0 ↔ ∃ s, F.eval s = true := by
  constructor
  · intro low
    by_contra no
    rw [level_empty F no hκ] at low
    exact lt_irrefl _ low
  · intro yes
    exact (level_bounds F hκ).2.trans_lt (neg_neg_of_pos ((area_pos F).mpr yes))

theorem necessary_dispersion (F : Formula n) (one : models F = 1) (hn : 0 < n) {κ : ℝ}
    (hκ : 0 < κ) (resolved : level F κ ≤ -(1/4)) : κ ≤ 2/(16:ℝ)^n := by
  have exactArea : area F = 1/(2*4^n) := by rw [area_eq,one,Nat.cast_one]
  have scale : (4:ℝ) ≤ 4^n := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hn)
  have tiny : area F ≤ 1/8 := by
    rw [exactArea,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have bound := (level_bounds F hκ).1.trans resolved
  have isolated : 1/4-area F ≤ area F^2/κ := by linarith
  have multiplied := (le_div_iff₀ hκ).mp isolated
  have necessary : κ ≤ 8*(area F)^2 := by
    nlinarith only [multiplied,mul_nonneg (sub_nonneg.mpr tiny) hκ.le]
  have power : ((4:ℝ)^n)^2 = 16^n := by rw [←pow_mul,mul_comm,pow_mul]; norm_num
  calc
    κ ≤ 8*(area F)^2 := necessary
    _ = _ := by rw [exactArea,div_pow,mul_pow,power]; ring

/-- Even the complete variational minimization has a small signal on
the matched files when the kinetic coefficient is fixed. -/
theorem fixed_error (s : ProbeFiles.Signs (n+1)) {κ ε : ℝ} (hκ : 0 < κ)
    (overlap : let a : ℝ := 1/(2*4^(n+1)); a+a^2/κ ≤ 2*ε) :
    ¬separates (level (RobustWitness.load (ProbeFiles.word s true)).source κ)
      (level (RobustWitness.load (ProbeFiles.word s false)).source κ) ε := by
  have no : ¬∃ a, (RobustWitness.load (ProbeFiles.word s false)).source.eval a = true := by
    rw [←models_pos,file_models]
    decide
  have a : area (RobustWitness.load (ProbeFiles.word s true)).source = 1/(2*4^(n+1)) := by
    rw [area_eq,file_models,ProbeFiles.names]
    simp
  obtain ⟨lo,hi⟩ := level_bounds (RobustWitness.load (ProbeFiles.word s true)).source hκ
  rw [a] at lo hi
  have ordered := hi.trans (neg_nonpos.mpr (by positivity))
  rw [level_empty _ no hκ,separates_iff ordered]
  dsimp at overlap
  linarith

end
end PhysicalPnp.FoldedSAT.Pulse
