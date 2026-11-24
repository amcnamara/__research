import PhysicalPnp.QuantumSearchHybrid
import PhysicalPnp.QuantumCoolingPinned
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Trade distinguishable classical setup records against coherent queries
to "is this the marked word?". Setup may inspect the whole source without
a work restriction, but the later circuit has only its retained record and
the phase oracle. On any target, success means returning that actual word. -/

namespace PhysicalPnp.QuantumSearchAdvice

open QuantumSearchHybrid (Reader success)
noncomputable section

variable {X S K : Type*} [Fintype X] [DecidableEq X] [Fintype S]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem record_bound (code : X→S) (reader : S→Reader X K) (t : ℕ) (p : ℝ)
    (works : ∀x,p≤success (reader (code x)) t x) :
    p*(Fintype.card X:ℝ)≤(Fintype.card S:ℝ)*(2*(t:ℝ)+1)^2 := by
  calc
    _ = ∑_ : X,p := by simp [mul_comm]
    _ ≤ ∑x,success (reader (code x)) t x := Finset.sum_le_sum (fun x _=>works x)
    _ ≤ ∑x : X,∑s : S,success (reader s) t x := Finset.sum_le_sum (fun x _=>
      Finset.single_le_sum (f:=fun s=>success (reader s) t x) (fun s _=>sq_nonneg _) (Finset.mem_univ (code x)))
    _ = ∑s : S,∑x : X,success (reader s) t x := Finset.sum_comm
    _ ≤ ∑_ : S,(2*(t:ℝ)+1)^2 := Finset.sum_le_sum (fun s _=>QuantumSearchHybrid.aggregate (reader s) t)
    _ = _ := by simp

abbrev Bits (n : ℕ) := Fin n→Bool

theorem bits {n s : ℕ} (code : Bits n→Bits s) (reader : Bits s→Reader (Bits n) K) (t : ℕ)
    (works : ∀x,4/5≤success (reader (code x)) t x) :
    4*2^n≤5*2^s*(2*t+1)^2 := by
  have h := record_bound code reader t (4/5) works
  simp [Fintype.card_fun] at h
  exact_mod_cast (show (4:ℝ)*2^n≤5*2^s*(2*(t:ℝ)+1)^2 by linarith)

theorem hundred_no_record (reader : Reader (Bits 100) K) (t : ℕ) (works : ∀x,4/5≤success reader t x) :
    500000000000000<t := by
  have test := bits (s:=0) (fun _ _=>false) (fun _=>reader) t works
  by_contra! low
  have bound : (2*t+1)^2≤(2*500000000000000+1)^2 := by gcongr
  norm_num at test bound
  omega

theorem hundred_1023 {s : ℕ} (code : Bits 100→Bits s) (reader : Bits s→Reader (Bits 100) K)
    (t : ℕ) (calls : t≤1023) (works : ∀x,4/5≤success (reader (code x)) t x) : 78≤s := by
  have test := bits code reader t works
  by_contra! small
  have cap : 2^s≤2^77 := Nat.pow_le_pow_right (by decide) (by omega)
  have dim : (2*t+1)^2≤2047^2 := by gcongr; omega
  have high := test.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 5 cap) dim)
  norm_num at high

theorem area {n : ℕ} [Nonempty S] (code : Bits n→S) (reader : S→Reader (Bits n) K) (t : ℕ)
    (p A planckArea : ℝ) (positive : 0<p) (scale : 0<planckArea)
    (works : ∀x,p≤success (reader (code x)) t x)
    (cap : Real.log (Fintype.card S:ℝ)≤A/(4*planckArea)) :
    4*planckArea*(Real.log p+n*Real.log 2-2*Real.log (2*t+1))≤A := by
  have test := record_bound code reader t p works
  simp only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat] at test
  have loc : (0:ℝ)<2*(t:ℝ)+1 := by positivity
  have count : (0:ℝ)<Fintype.card S := by exact_mod_cast Fintype.card_pos
  have logs := Real.log_le_log (by positivity) test
  rw [Real.log_mul positive.ne' (by positivity),Real.log_pow,Real.log_mul count.ne' (by positivity),
    Real.log_pow] at logs
  have half : Real.log p+n*Real.log 2-2*Real.log (2*t+1)≤A/(4*planckArea) := by
    norm_num at logs
    linarith
  simpa [mul_comm] using (le_div_iff₀ (by positivity : 0<4*planckArea)).mp half

/-- The same targets have ordinary signed unit files. Without the black-box
access restriction a single pass gives every target bit, on every input. -/
theorem raw_control (x : Bits n) :
    QuantumCoolingPinned.scan .top (HistoryCNF.serialize (QuantumCoolingPinned.formula x)) =
      (List.ofFn x,(HistoryCNF.serialize (QuantumCoolingPinned.formula x)).length) := by
  exact Prod.ext (QuantumCoolingPinned.ordinary_witness x).1 (QuantumCoolingPinned.ordinary_witness x).2

end
end PhysicalPnp.QuantumSearchAdvice
