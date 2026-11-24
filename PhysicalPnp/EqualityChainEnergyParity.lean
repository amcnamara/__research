import PhysicalPnp.EqualityChainMoments
import Mathlib.Algebra.Order.Floor.Ring

/-! The equality chains have identical low-order unpinned power moments.
The parity of a single measured energy gives the SAT verdict on every
individual configuration, with any preparation or sampling distribution. -/
namespace PhysicalPnp.EqualityChainMoments

open EqualityChainCut (violations)
open WarmEqualityChain (formula)
open HotChain (energy mismatch)

theorem walls_mod_two (n : ℕ) (l r : Bool) (x : HotChain.Spins n) :
    energy n l r x % 2 = mismatch l r := by
  induction n generalizing l with
  | zero => cases l <;> cases r <;> rfl
  | succ n ih =>
    rw [energy, Nat.add_mod, ih]
    cases l <;> cases r <;> cases x 0 <;> decide

theorem energy_parity (n : ℕ) (b : Bool) (x : Fin (n+1) → Bool) :
    decide (violations (formula n b) x % 2 = 0) = b := by
  rw [chain_energy, walls_mod_two]
  cases b <;> decide

/-- Counts reported in energy units with less than half a unit of error
are recovered by rounding. Evenness works on an arbitrary measured state. -/
theorem one_read (n : ℕ) (b : Bool) (x : Fin (n+1) → Bool) (report : ℝ)
    (accurate : |report - violations (formula n b) x| < 1/2) :
    decide ((⌊report+1/2⌋ : ℤ) % 2 = 0) = b := by
  let v := violations (formula n b) x
  have h : |report - (v:ℝ)| < 1/2 := accurate
  obtain ⟨lo, hi⟩ := abs_lt.mp h
  have rounded : ⌊report+1/2⌋ = (v:ℤ) := Int.floor_eq_iff.mpr (by push_cast; exact ⟨by linarith, by linarith⟩)
  rw [rounded]
  have parity : ((v:ℤ) % 2 = 0) ↔ v % 2 = 0 := by omega
  calc
    _ = decide (v % 2 = 0) := Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using parity)
    _ = b := energy_parity n b x

theorem half_unit_ambiguous (n : ℕ) :
    ∃ (x : Fin (n+1) → Bool) (r : ℝ),
      |r - violations (formula n false) x| ≤ 1/2 ∧ |r - violations (formula n true) x| ≤ 1/2 := by
  refine ⟨fun _ => true, 1/2, ?_⟩
  have flat (k : ℕ) (b : Bool) : energy k true b (fun _ => true) = mismatch true b := by
    induction k with
    | zero => rfl
    | succ k ih => simpa [energy, mismatch, Fin.tail] using ih
  rw [chain_energy,chain_energy,flat,flat]
  norm_num [mismatch, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]

end PhysicalPnp.EqualityChainMoments
