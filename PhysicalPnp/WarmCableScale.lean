import PhysicalPnp.IsingPatchLayout
import Mathlib.Tactic

/-! Length and multiplicity of the actual verifier cables. The sum of
their warm endpoint attenuations is exponentially small in patch order. -/

namespace PhysicalPnp.WarmCableScale

open IsingPatchLayout (terminalRow span steps depth)
open IsingPatchNetwork (Cable)

theorem cable_length (e : Cable N) : 2*N ≤ steps e := by
  obtain ⟨⟨⟨i,j⟩,ij⟩,a⟩ := e
  let e : Cable N := (⟨(i,j),ij⟩,a)
  have i_lt_j : i.val < j.val := ij
  have nlarge : 2 ≤ N := by have := j.isLt; omega
  have start : terminalRow e false = (a.val+4*j.val)+(4*N+1)*i.val := by
    change _+ (N*4+1)*i.val = _
    change (a.val+4*j.val)+(N*4+1)*i.val = _
    ring
  have finish : terminalRow e true = (a.val+4*i.val)+(4*N+1)*j.val := by
    change (a.val+4*i.val)+(N*4+1)*j.val = _
    ring
  have coeff : 4*N+1 = (4*N-3)+4 := by omega
  have step := Nat.mul_le_mul_left (4*N-3) (Nat.succ_le_of_lt i_lt_j)
  rw [Nat.mul_succ] at step
  have space : 4*N-3 ≤ span e := by
    unfold span
    rw [start,finish,coeff,Nat.add_mul,Nat.add_mul]
    omega
  change 2*N ≤ depth e + span e + depth e
  omega

theorem count (N : ℕ) : Fintype.card (Cable N) ≤ 4*N^2 := by
  let embed (e : Cable N) : (Fin N × Fin N) × Fin 4 := (e.1.val,e.2)
  have inject : Function.Injective embed := fun _ _ h =>
    Prod.ext (Subtype.ext (congrArg (fun p : (Fin N × Fin N) × Fin 4 => p.1) h))
      (congrArg (fun p : (Fin N × Fin N) × Fin 4 => p.2) h)
  simpa only [Fintype.card_prod,Fintype.card_fin,pow_two,mul_comm 4] using Fintype.card_le_of_injective embed inject

private theorem two_linear (N : ℕ) : 2*N ≤ 2^N := by
  induction N with
  | zero => decide
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n =>
      rw [pow_succ]
      omega

theorem count_exponential (N : ℕ) : Fintype.card (Cable N) ≤ 4^N := by
  calc
    _ ≤ 4*N^2 := count N
    _ = (2*N)^2 := by ring
    _ ≤ (2^N)^2 := Nat.pow_le_pow_left (two_linear N) 2
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

def loss (N : ℕ) : ℚ := (1/7 : ℚ)^(2*N)

theorem attenuation (e : Cable N) : (1/7:ℚ)^(steps e) ≤ loss N :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (cable_length e)

theorem total_loss (N : ℕ) : (Fintype.card (Cable N):ℚ)*loss N ≤ (1/8:ℚ)^N := by
  have c : (Fintype.card (Cable N):ℚ) ≤ (4:ℚ)^N := by exact_mod_cast count_exponential N
  calc
    _ ≤ (4:ℚ)^N * loss N := mul_le_mul_of_nonneg_right c (by unfold loss; positivity)
    _ = ((4:ℚ)*(1/7)^2)^N := by rw [loss,pow_mul,← mul_pow]
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- For a relative tolerance 2^-N, half the allowance covers the lower
tail of the product and inversion covers the upper tail. -/
theorem half_allowance (N : ℕ) (positive : 0 < N) :
    (Fintype.card (Cable N):ℚ)*loss N ≤ (1/2:ℚ)^N/2 := by
  apply (total_loss N).trans
  have shrink : (1/4:ℚ)^N ≤ 1/4 := by
    simpa only [pow_one] using pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤1/4)
      (by norm_num : (1/4:ℚ)≤1) (show 1≤N by omega)
  rw [show (1/8:ℚ)=(1/2)*(1/4) by norm_num,mul_pow]
  have out := mul_le_mul_of_nonneg_left shrink (show 0≤(1/2:ℚ)^N by positivity)
  linarith only [out, show 0≤(1/2:ℚ)^N by positivity]

end PhysicalPnp.WarmCableScale
