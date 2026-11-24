import PhysicalPnp.QuantumSearchPulseDecision

/-! For a pulse with Hamiltonian E times the diagonal candidate projector,
the accepted subspace acquires exp(−i E Δt/ℏ) and its complement acquires
phase one. Energy times duration has units of action. A strength cap yields
an elapsed-time consequence for the time spent exposing the oracle. -/
namespace PhysicalPnp.QuantumSearchPulse

noncomputable section

def angles (energy duration : ℕ→ℝ) (hbar : ℝ) (j : ℕ) : ℝ := -(energy j*duration j/hbar)
def exposure (energy duration : ℕ→ℝ) (t : ℕ) : ℝ := ∑j∈Finset.range t,|energy j| * duration j
def elapsed (duration : ℕ→ℝ) (t : ℕ) : ℝ := ∑j∈Finset.range t,duration j

theorem action_units (energy duration : ℕ→ℝ) (hbar : ℝ) (hb : 0<hbar) (t : ℕ)
    (times : ∀j<t,0≤duration j) : action (angles energy duration hbar) t=exposure energy duration t/hbar := by
  rw [action,exposure,Finset.sum_div]
  exact Finset.sum_congr rfl (fun j hj=>by
    rw [angles,abs_neg,abs_div,abs_mul,abs_of_nonneg (times j (Finset.mem_range.mp hj)),abs_of_pos hb])

theorem exposure_le (energy duration : ℕ→ℝ) (t : ℕ) (cap : ℝ)
    (times : ∀j<t,0≤duration j) (strengths : ∀j<t,|energy j|≤cap) :
    exposure energy duration t≤cap*elapsed duration t := by
  rw [exposure,elapsed,Finset.mul_sum]
  exact Finset.sum_le_sum (fun j hj=>mul_le_mul_of_nonneg_right
    (strengths j (Finset.mem_range.mp hj)) (times j (Finset.mem_range.mp hj)))

theorem time_bound {N D : ℕ} (energy duration : ℕ→ℝ) (hbar cap : ℝ) (hb : 0<hbar) (dim : 0<D) (t : ℕ)
    (times : ∀j<t,0≤duration j) (strengths : ∀j<t,|energy j|≤cap)
    (bound : (N:ℝ)≤5*D*chordCost (angles energy duration hbar) t^2) :
    Real.sqrt ((N:ℝ)/(5*D))*hbar≤cap*elapsed duration t := by
  have cost := sqrt_action _ _ dim (action_bound _ _ bound)
  rw [action_units _ _ _ hb _ times] at cost
  exact ((le_div_iff₀ hb).mp cost).trans (exposure_le energy duration t cap times strengths)

/-- Equal subdivision of an interval leaves the total absolute action
unchanged, including when signs differ between public pulses. -/
theorem sliced_action (θ : ℕ→ℝ) (t k : ℕ) (positive : 0<k) :
    (∑j∈Finset.range t,∑_s∈Finset.range k,|θ j/(k:ℝ)|)=action θ t := by
  unfold action
  apply Finset.sum_congr rfl
  intro j _
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,abs_div,abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ)≤k)]
  have nz : (k:ℝ)≠0 := by exact_mod_cast positive.ne'
  field_simp

end
end PhysicalPnp.QuantumSearchPulse
