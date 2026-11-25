import PhysicalPnp.FoldedPulseGroundBounds
import PhysicalPnp.FoldedPulseTrial
import PhysicalPnp.UnitIntervalTrialSeedResponse
import PhysicalPnp.FoldedSATEvaluatorVerifier

/-! A dyadic kinetic coefficient gives every raw instance a constant
variational decision gap. A specified chamber's Rayleigh form has one of
two rational values. Its assignment is an ordinary finite certificate. -/
namespace PhysicalPnp.FoldedSAT.Pulse

open RobustWitness (Formula load)
open IntervalVariationalEnergy (State ground trial)
open UnitIntervalTrialSeed (amplitude)
open UnitIntervalKinetic (energy)

noncomputable section

def dispersion (n : ℕ) : ℝ := 1/(128*16^n)

theorem dispersion_pos (n : ℕ) : 0 < dispersion n := by unfold dispersion; positivity

theorem dispersion_dyadic (n : ℕ) : dispersion n = 1/(2:ℝ)^(4*n+7) := by
  rw [dispersion,pow_add,pow_mul]
  norm_num
  ring

theorem coefficient_bits (w : Word) :
    (2^(4*(load w).names+7) : ℕ).size = 4*(load w).names+8 ∧
    (2^(4*(load w).names+7) : ℕ).size ≤ 4*w.length+8 := by
  have size := RobustWitness.dimension w
  rw [Nat.size_pow]
  omega

def seed : State := ⟨amplitude,UnitIntervalTrialSeed.smooth,UnitIntervalTrialSeed.unit⟩

theorem centered : Focus.Centered seed.amplitude := by
  intro t h
  obtain ⟨lo,hi⟩ := UnitIntervalTrialSeed.support (show amplitude t ≠ 0 from h)
  exact ⟨lo.le,hi.le⟩

def state (s : Fin n → Bool) : State := Focus.chamberState s seed centered

theorem state_energy (s : Fin n → Bool) : energy (deriv (state s).amplitude) = 48*16^n := by
  change energy (deriv (Focus.localize s amplitude)) = _
  rw [Focus.local_energy s UnitIntervalTrialSeed.smooth (Focus.deriv_vanish centered),UnitIntervalTrialSeed.kinetic]
  ring

theorem state_response (F : Formula n) (s : Fin n → Bool) :
    IntervalVariationalEnergy.interaction (value F) (state s) = if F.eval s then 449/512 else 0 := by
  rw [state,Focus.chamber_response]
  exact congrArg (fun z : ℝ => if F.eval s then z else 0) UnitIntervalTrialSeed.response

theorem chamber_trial (F : Formula n) (s : Fin n → Bool) :
    trial (dispersion n) (value F) (state s) = if F.eval s then -(257/512) else 3/8 := by
  rw [trial,state_energy,state_response,dispersion]
  have pos : (16:ℝ)^n ≠ 0 := by positivity
  cases F.eval s <;> norm_num <;> field_simp <;> ring

theorem energy_certificate (F : Formula n) (s : Fin n → Bool) :
    Evaluator.Certificate.check F (Evaluator.Certificate.witness s) = true ↔
      trial (dispersion n) (value F) (state s) < -(1/2) := by
  rw [Evaluator.Certificate.check_witness,chamber_trial]
  cases F.eval s <;> norm_num

theorem ground_gap (F : Formula n) :
    if 0 < models F then level F (dispersion n) ≤ -(257/512) else level F (dispersion n) = 0 := by
  split
  · rename_i positive
    obtain ⟨s,h⟩ := (models_pos F).mp positive
    exact (IntervalVariationalEnergy.ground_le (dispersion_pos n).le
      (continuous_value F).continuousOn (state s)).trans_eq (by simp [chamber_trial,h])
  · rename_i no
    exact level_empty F (fun h => no ((models_pos F).mpr h)) (dispersion_pos n)

/-- Both a continuous pointwise perturbation of the entire potential
and an independent final scalar readout error are included here. -/
theorem noisy_ground (F : Formula n) (V : ℝ → ℝ) (v : ContinuousOn V (Set.Icc 0 1))
    (close : ∀ x ∈ Set.Icc 0 1, |V x-value F x| ≤ 1/16) (r : ℝ)
    (read : |r-ground (dispersion n) V| ≤ 1/16) :
    r < -(1/4) ↔ ∃ s, F.eval s = true := by
  have perturb := IntervalVariationalEnergy.perturbation (dispersion_pos n).le v (continuous_value F).continuousOn close
  change |ground (dispersion n) V-level F (dispersion n)| ≤ 1/16 at perturb
  obtain ⟨a,b⟩ := abs_le.mp perturb
  obtain ⟨c,d⟩ := abs_le.mp read
  rw [←models_pos]
  have gap := ground_gap F
  split at gap
  · rename_i yes
    exact iff_of_true (by linarith) yes
  · rename_i no
    exact iff_of_false (by linarith) no

def groundLanguage : Language := fun w =>
  let b := load w
  decide (level b.source (dispersion b.names) < -(1/4))

theorem groundLanguage_eq : groundLanguage = HistoryCNF.binarySATLanguage := by
  funext w
  apply Bool.eq_iff_iff.mpr
  simp only [groundLanguage,decide_eq_true_eq,HistoryCNF.binarySATLanguage_correct]
  let F := (load w).source
  exact (noisy_ground F (value F) (continuous_value F).continuousOn (fun _ _ => by simp)
    (ground (dispersion (load w).names) (value F)) (by simp)).trans
    (RobustWitness.load_sat w)

theorem ground_inP_iff : InP groundLanguage ↔ PEqualsNP := by
  rw [groundLanguage_eq,HistoryWriter.Reduction.raw_sat_iff]

end
end PhysicalPnp.FoldedSAT.Pulse
