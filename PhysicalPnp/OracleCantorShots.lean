import PhysicalPnp.OracleCantorCode
import PhysicalPnp.Precision

/-! Sampling the fixed ternary-digit readout on independent preparations.
A one-bit change at a long but known word has a doubly exponentially
small effect on this particular detector. -/
namespace PhysicalPnp.OracleCantorCode

open OraclePhysical (Oracle unary)
noncomputable section

def singleton (w : Word) : Oracle := fun v => v == w

theorem no_marks : signal (fun _ => false) = 0 := by simp [signal]

theorem single_mark (w : Word) : signal (singleton w) = weight (rank w) := by
  rw [signal,tsum_eq_single (rank w)]
  · simp [singleton,show index.symm (rank w)=w from index.symm_apply_apply w]
  · intro i ne
    have different : index.symm i ≠ w := fun h => ne (by simpa using congrArg index h)
    simp [singleton,different]

theorem first_rank (n : ℕ) : rank (unary n)+1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [unary,List.replicate_succ,rank,Bool.false_eq_true,if_false,pow_succ] at *; omega

theorem first_mass (n : ℕ) : signal (singleton (unary n)) = 2 / (3:ℝ)^(2^n) := by
  rw [single_mark,weight,← first_rank n,pow_succ,div_pow]
  field_simp
  ring

/-- The test may branch on every reply and randomize its final decision.
All copies use the same fixed address distribution and detector. -/
theorem shots (n t : ℕ) (test : Precision.ShotTest t)
    (empty : test.accept (signal (fun _ => false)) ≤ 1/3)
    (hit : 2/3 ≤ test.accept (signal (singleton (unary n)))) : 3^(2^n) ≤ 4*t := by
  rw [no_marks] at empty
  rw [first_mass] at hit
  let d : ℝ := 3^(2^n)
  have positive : 0<d := by dsimp [d]; positivity
  have full : (3:ℝ) ≤ d := by
    calc (3:ℝ) = 3^1 := by norm_num
         _ ≤ d := pow_le_pow_right₀ (by norm_num) (Nat.one_le_two_pow)
  have p : 2/d ∈ Set.Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one positive).mpr (by linarith)⟩
  have cost := test.shots_times_rate p empty hit
  rw [← mul_div_assoc,le_div_iff₀ positive] at cost
  have result : (3:ℝ)^(2^n) ≤ 4*(t:ℝ) := by change d ≤ _; linarith
  exact_mod_cast result

theorem three_bit_shots (t : ℕ) (test : Precision.ShotTest t)
    (empty : test.accept (signal (fun _ => false)) ≤ 1/3)
    (hit : 2/3 ≤ test.accept (signal (singleton (unary 3)))) : 1641 ≤ t := by
  have bound := shots 3 t test empty hit
  norm_num at bound
  omega

end
end PhysicalPnp.OracleCantorCode
