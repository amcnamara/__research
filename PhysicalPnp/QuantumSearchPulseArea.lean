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

theorem halving_budget (n : ℕ) (planckArea S : ℝ) (positive : 0 < S) :
    4*planckArea*(n*Real.log 2-Real.log 5-2*Real.log (S/2)) =
      4*planckArea*(n*Real.log 2-Real.log 5-2*Real.log S) + 8*planckArea*Real.log 2 := by
  rw [Real.log_div positive.ne' (by norm_num)]
  ring

/-- An advice region of at most b bits of horizon capacity leaves the
square-root search exponent on every remaining bit, even for a mixed register. -/
theorem unheld_bits (u b d : ℕ) (area planckArea S : ℝ) (scale : 0 < planckArea)
    (dimension : 0 < d)
    (entropy : Real.log (d:ℝ) ≤ area/(4*planckArea))
    (available : area ≤ 4*planckArea*(b*Real.log 2))
    (budget : (2:ℝ)^(u+b) ≤ 5*d*S^2) : (2:ℝ)^u ≤ 5*S^2 := by
  have size : (d:ℝ) ≤ 2^b := by
    apply (Real.log_le_log_iff (by exact_mod_cast dimension) (by positivity)).mp
    rw [Real.log_pow]
    apply entropy.trans
    apply (div_le_iff₀ (by positivity : 0 < 4*planckArea)).mpr
    linarith
  rw [pow_add] at budget
  have larger : (2:ℝ)^u * 2^b ≤ (5*S^2)*2^b := by
    calc
      _ ≤ 5*d*S^2 := budget
      _ = (5*S^2)*d := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left size (by positivity)
  exact le_of_mul_le_mul_right larger (by positivity)

theorem twenty_of_hundred (d : Device A (Bits 100) K) (θ : ℕ → ℝ) (t : ℕ)
    (m : Measurement (State (Bits 100) K) Y) (ρ : Bits 100 → QuantumSearchMixedAdvice.Density A)
    (yes : ∀ w, 4/5 ≤ born d θ (candidate (raw w (w 0))) t m (ρ w).op)
    (no : ∀ w, born d θ (candidate (raw w (!w 0))) t m (ρ w).op ≤ 1/5)
    (area planckArea : ℝ) (scale : 0 < planckArea)
    (entropy : Real.log (Fintype.card A:ℝ) ≤ area/(4*planckArea))
    (available : area ≤ 4*planckArea*(20*Real.log 2)) : 490000000000 < action θ t := by
  have bound := unheld_bits 80 20 (Fintype.card A) area planckArea (chordCost θ t) scale
    Fintype.card_pos entropy (by simpa using available) (density_file_bound (n:=99) d θ t m ρ yes no)
  by_contra! small
  have sq := pow_le_pow_left₀ (chordCost_nonneg θ t) ((chordCost_le_action θ t).trans small) 2
  norm_num at bound sq
  linarith

end
end PhysicalPnp.QuantumSearchPulse
