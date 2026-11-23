import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Exact rational Gibbs weights for integer energies. The fugacity z is the
weight of a single violation in units in which a defect costs one. -/

namespace PhysicalPnp.Gibbs

variable {A : Type*} [Fintype A]

def partition (E : A → ℕ) (z : ℚ) : ℚ := ∑ a, z ^ E a

def meanEnergy (E : A → ℕ) (z : ℚ) : ℚ :=
  (∑ a, (E a : ℚ) * z ^ E a) / partition E z

theorem partition_pos [Nonempty A] (E : A → ℕ) {z : ℚ} (hz : 0 < z) : 0 < partition E z :=
  Finset.sum_pos (fun _ _ => pow_pos hz _) Finset.univ_nonempty

theorem partition_ge_one_of_zero {E : A → ℕ} {z : ℚ} (hz : 0 ≤ z) (zero : ∃ a, E a = 0) :
    1 ≤ partition E z := by
  obtain ⟨a, ha⟩ := zero
  simpa [partition, ha] using
    (Finset.single_le_sum (fun i _ => pow_nonneg hz (E i)) (Finset.mem_univ a))

private theorem weighted_energy_le (e : ℕ) {z : ℚ} (hz : 0 ≤ z) (cold : z ≤ 1 / 2) :
    (e : ℚ) * z ^ e ≤ z := by
  cases e with
  | zero => simpa using hz
  | succ e =>
    have coeff : (e : ℚ) + 1 ≤ (2 : ℚ) ^ e := by
      exact_mod_cast (Nat.lt_two_pow_self (n := e))
    have weight : ((e : ℚ) + 1) * z ^ e ≤ 1 := calc
      _ ≤ (2 : ℚ) ^ e * z ^ e := mul_le_mul_of_nonneg_right coeff (pow_nonneg hz _)
      _ = (2 * z) ^ e := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    simpa only [Nat.cast_succ, pow_succ, ← mul_assoc, one_mul] using
      mul_le_mul_of_nonneg_right weight hz

/-- One accepting configuration competes against all excited configurations combined.
No assumption about the number of minimizing configurations is required. -/
theorem mean_le_of_zero [Nonempty A] {E : A → ℕ} {z : ℚ} (hz : 0 < z) (cold : z ≤ 1 / 2)
    (zero : ∃ a, E a = 0) : meanEnergy E z ≤ (Fintype.card A : ℚ) * z := by
  have low := partition_ge_one_of_zero hz.le zero
  have weighted : (∑ a, (E a : ℚ) * z ^ E a) ≤ (Fintype.card A : ℚ) * z := calc
    _ ≤ ∑ _ : A, z := Finset.sum_le_sum (fun a _ => weighted_energy_le (E a) hz.le cold)
    _ = _ := by simp
  apply (div_le_iff₀ (partition_pos E hz)).mpr
  exact weighted.trans (le_mul_of_one_le_right (by positivity) low)

theorem mean_ge_one_of_no_zero [Nonempty A] {E : A → ℕ} {z : ℚ}
    (hz : 0 < z) (no : ¬∃ a, E a = 0) : 1 ≤ meanEnergy E z := by
  apply (le_div_iff₀ (partition_pos E hz)).mpr
  rw [one_mul]
  apply Finset.sum_le_sum
  intro a _
  have pos : 0 < E a := Nat.pos_of_ne_zero (fun h => no ⟨a, h⟩)
  exact le_mul_of_one_le_left (pow_nonneg hz.le _) (by exact_mod_cast pos)

end PhysicalPnp.Gibbs
