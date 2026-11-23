import PhysicalPnp.GroundReadoutGateTwoSided

/-! Transfer a uniform bound on changes of a Boolean decision under one
corrupted occurrence to worst-input error for any finite mixture. This
step permits arbitrary decisions computed from the instrument readings. -/

namespace PhysicalPnp.GroundReadoutBatchCounting

open GroundReadoutGateSoundLower (Row accepted criticalWord critical_valid acceptance)
open GroundReadoutGateCorruption (fault fault_invalid badAccepted)
open GroundReadoutGateTwoSided (Guarantees fault_mass)

/-- Each deterministic setting has its own count of trials it can distinguish.
Weights may also be used to account for its actual execution cost. -/
theorem averaged_cost [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (R : I → Row b → Prop) (sign : Fin b → Bool) (work : I → ℕ)
    (localBudget : ∀ i, (accepted sign (R i)).card * b ≤
      (badAccepted sign (R i)).card + work i)
    (α β : ℚ) (guarantee : Guarantees mass R sign α β) :
    (3 : ℚ)^b * (b * (1 - α - β)) ≤ ∑ i, mass i * work i := by
  classical
  let good := ∑ w : GroundReadoutGateSoundLower.Word b, acceptance mass R (criticalWord sign w)
  let bad := ∑ p : GroundReadoutGateSoundLower.Word b × Fin b, acceptance mass R (fault sign p.1 p.2)
  have counts (i : I) : ((accepted sign (R i)).card : ℚ) * b ≤
      (badAccepted sign (R i)).card + work i := by exact_mod_cast localBudget i
  have gap : good * b ≤ bad + ∑ i, mass i * work i := calc
    _ = ∑ i, mass i * (((accepted sign (R i)).card : ℚ) * b) := by
      rw [show good = _ from GroundReadoutGateSoundLower.total_acceptance mass R sign,
        Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, mass i * (((badAccepted sign (R i)).card : ℚ) + work i) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (counts i) (nonneg i)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, bad, fault_mass]
  have enough : (3 : ℚ)^b * (1 - α) ≤ good := calc
    _ = ∑ _ : GroundReadoutGateSoundLower.Word b, (1 - α) := by
      simp [GroundReadoutGateSoundLower.Word]
      ring
    _ ≤ _ := Finset.sum_le_sum fun w _ => guarantee.1 _ (critical_valid sign w)
  have small : bad ≤ (3 : ℚ)^b * b * β := calc
    _ ≤ ∑ _ : GroundReadoutGateSoundLower.Word b × Fin b, β :=
      Finset.sum_le_sum fun p _ => guarantee.2 _ (fault_invalid sign p.1 p.2)
    _ = _ := by simp [GroundReadoutGateSoundLower.Word]
  have legal := mul_le_mul_of_nonneg_right enough (by positivity : (0 : ℚ) ≤ b)
  linarith only [legal, gap, small]

/-- The two experiments use one uniformly chosen critical word. The second
also chooses the fault index uniformly. A deterministic setting can lose
at most `cap * 3^b` acceptances among these paired trials. -/
theorem averaged [Fintype I] (mass : I → ℚ) (nonneg : ∀ i, 0 ≤ mass i)
    (unit : ∑ i, mass i = 1) (R : I → Row b → Prop) (sign : Fin b → Bool) (cap : ℕ)
    (localBudget : ∀ i, (accepted sign (R i)).card * b ≤
      (badAccepted sign (R i)).card + 3^b * cap)
    (α β : ℚ) (guarantee : Guarantees mass R sign α β) :
    (b : ℚ) * (1 - α - β) ≤ cap := by
  have scaled := averaged_cost mass nonneg R sign (fun _ => 3^b*cap) localBudget α β guarantee
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.sum_mul, unit, one_mul] at scaled
  exact le_of_mul_le_mul_left scaled (by positivity)

end PhysicalPnp.GroundReadoutBatchCounting
