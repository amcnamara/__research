import PhysicalPnp.VerifierMaskPhysicalWindow
import PhysicalPnp.IsingLocalHierarchy

/-! A fixed polynomial copy budget times the padded flag's single-copy
acceptance probability eventually falls below any positive reciprocal integer.
Each cutoff applies to every raw word and allowed copy count. -/
namespace PhysicalPnp.VerifierMaskPhysicalWindow

open VerifierMaskHornRepeat (pad pad_length)
open VerifierMaskSlotSuperposition (born)
open private pow_dominates from PhysicalPnp.IsingLocalHierarchy

theorem eventual_error (C d B : ℕ) (pos : 0<B) : ∃N : ℕ, ∀x : Word, N≤x.length →
    ∀q : ℕ, q≤C*((pad x).length+1)^d → (q:ℝ)*born (pad x)<1/(B:ℝ) := by
  obtain ⟨m,large⟩:=Filter.eventually_atTop.mp (pow_dominates (B*C*16^d) d)
  refine ⟨m+1,?_⟩
  intro x long q count
  have size : (pad x).length+1≤16*x.length := by rw [pad_length]; omega
  have few : B*q<2^x.length := by
    calc
      B*q ≤ B*(C*(16*x.length)^d) :=
        Nat.mul_le_mul_left _ (count.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size d)))
      _ = (B*C*16^d)*x.length^d := by rw [mul_pow]; ring
      _ < 2^x.length := large x.length (by omega)
  have decay:= (pad_window x).2
  rw [pad_length,Nat.mul_div_cancel_left _ (by decide : 0<15)] at decay
  have rate : born (pad x)≤(1/2:ℝ)^x.length :=
    decay.trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have small : (B:ℝ)*q<(2:ℝ)^x.length := by exact_mod_cast few
  calc
    (q:ℝ)*born (pad x) ≤ q*(1/2:ℝ)^x.length := mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg q)
    _ = (q:ℝ)/(2:ℝ)^x.length := by simp [div_pow,div_eq_mul_inv]
    _ < 1/(B:ℝ) := (div_lt_div_iff₀ (by positivity) (Nat.cast_pos.mpr pos)).mpr
      (by simpa [mul_comm] using small)

theorem eventual_perturbation (C d : ℕ) : ∃N : ℕ, ∀x : Word, N≤x.length →
    ∀q : ℕ, q≤C*((pad x).length+1)^d → (q:ℝ)*born (pad x)<1/6 :=
  eventual_error C d 6 (by decide)

end PhysicalPnp.VerifierMaskPhysicalWindow
