import PhysicalPnp.QuantumSearchPulseRaw

/-! Combine the finite marked-projector exposure budget with an explicitly
hypothesized horizon entropy cap on the held advice register. The register
dimension, maximum oracle energy and physical oracle exposure time occur
in a single inequality for the same marked-versus-empty raw files. -/
namespace PhysicalPnp.QuantumSearchPulse

open QuantumCoolingPinned (Bits)
open QuantumSearchHybrid (State)
open QuantumSearchRegister (Device)
open QuantumSearchDecision (Measurement)
open QuantumSearchDecisionRaw (raw)
noncomputable section

private theorem area_of_budget {n d : ℕ} (actionBudget area planckArea : ℝ) (dim : 0<d)
    (nonnegative : 0≤actionBudget) (scale : 0<planckArea)
    (information : (2:ℝ)^n≤5*d*actionBudget^2)
    (entropy : Real.log (d:ℝ)≤area/(4*planckArea)) :
    4*planckArea*(n*Real.log 2-Real.log 5-2*Real.log actionBudget)≤area := by
  have positive : 0<actionBudget := by
    by_contra! small
    have zero : actionBudget=0 := le_antisymm small nonnegative
    rw [zero] at information
    have prohibited : (0:ℝ)<2^n := by positivity
    norm_num at information
    linarith
  have dimension : 0<(d:ℝ) := by exact_mod_cast dim
  have logs := Real.log_le_log (by positivity) information
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) dimension.ne',Real.log_pow] at logs
  have size : (n:ℝ)*Real.log 2-Real.log 5-2*Real.log actionBudget≤area/(4*planckArea) := by
    push_cast at logs
    linarith
  simpa only [mul_comm (4*planckArea)] using (le_div_iff₀ (by positivity : 0<4*planckArea)).mp size

variable {A K Y : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]

theorem density_area_time (d : Device A (Bits (n+1)) K) (energy duration : ℕ→ℝ) (t : ℕ)
    (hbar maxEnergy area planckArea : ℝ) (hb : 0<hbar) (scale : 0<planckArea)
    (times : ∀j<t,0≤duration j) (powers : ∀j<t,|energy j|≤maxEnergy)
    (m : Measurement (State (Bits (n+1)) K) Y) (ρ : Bits (n+1)→QuantumSearchMixedAdvice.Density A)
    (yes : ∀w,4/5≤born d (angles energy duration hbar) (candidate (raw w (w 0))) t m (ρ w).op)
    (no : ∀w,born d (angles energy duration hbar) (candidate (raw w (!w 0))) t m (ρ w).op≤1/5)
    (entropy : Real.log (Fintype.card A:ℝ)≤area/(4*planckArea)) :
    4*planckArea*((n+1:ℕ)*Real.log 2-Real.log 5-2*Real.log (maxEnergy*elapsed duration t/hbar))≤area := by
  let θ := angles energy duration hbar
  have phase : chordCost θ t≤maxEnergy*elapsed duration t/hbar := calc
    chordCost θ t ≤ action θ t := chordCost_le_action θ t
    _ = exposure energy duration t/hbar := action_units energy duration hbar hb t times
    _ ≤ _ := div_le_div_of_nonneg_right (exposure_le energy duration t maxEnergy times powers) hb.le
  have limited := density_file_bound d θ t m ρ yes no
  apply area_of_budget _ area planckArea Fintype.card_pos ((chordCost_nonneg θ t).trans phase) scale _ entropy
  exact limited.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (chordCost_nonneg θ t) phase 2) (by positivity))

end
end PhysicalPnp.QuantumSearchPulse
