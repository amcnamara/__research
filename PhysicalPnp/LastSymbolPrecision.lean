import PhysicalPnp.LastSymbolReadout
import PhysicalPnp.VerifierReadoutDecision

/-! Absolute fixed-point precision of the improvement probability on the same
two last-bit inputs. The reader sees a single signed integer tick count. Every
report within one grid cell of the true equilibrium probability is admissible. -/

namespace PhysicalPnp.LastSymbolPrecision

open LastSymbolReadout (instanceFor)
open VerifierReadoutPrecision (record sites)
open IsingTwoTrackVerifier (order)
open RationalReconstruction (dyadic)

def cell (b : ℕ) : ℚ := 1/2^b

private theorem one_tick (b : ℕ) : dyadic 1 b = cell b := by
  simp [dyadic,cell,Rat.divInt_eq_div]

theorem null_record (n : ℕ) : record (instanceFor false n)=0 := by
  apply VerifierReadoutPrecision.record_zero
  intro hit
  have h := (LastSymbolControl.improves_iff _).mp hit
  simp at h

/-- A common randomized interpretation of signed ticks must meet its error
guarantee on every allowed reading on each of the two inputs. -/
def Robust (n b : ℕ) :=
  ∃ read : ℤ → ℝ, (∀ i, 0≤read i ∧ read i≤1) ∧
    (∀ i, |dyadic i b - record (instanceFor false n)|≤cell b → read i≤1/3) ∧
    (∀ i, |dyadic i b - record (instanceFor true n)|≤cell b → 2/3≤read i)

theorem distinguish_iff (n b : ℕ) : Robust n b ↔ 2*cell b<record (instanceFor true n) := by
  let p := record (instanceFor true n)
  have positive : 0≤p := (VerifierReadoutPrecision.interval _).1
  have width : 0≤cell b := by unfold cell; positivity
  constructor
  · rintro ⟨read,_,no,yes⟩
    by_contra! overlap
    have low := no 1 (by rw [one_tick,null_record,sub_zero,abs_of_nonneg width])
    have high := yes 1 (by
      rw [one_tick,abs_le]
      change -cell b≤cell b-p ∧ cell b-p≤cell b
      change p≤2*cell b at overlap
      constructor <;> linarith)
    linarith
  · intro apart
    refine ⟨fun i => if cell b<dyadic i b then 1 else 0,fun i => ?_,?_,?_⟩
    · dsimp only
      by_cases h : cell b<dyadic i b <;> norm_num [h]
    · intro i measured
      rw [null_record,sub_zero] at measured
      dsimp only
      rw [if_neg (not_lt_of_ge ((le_abs_self _).trans measured))]
      norm_num
    · intro i measured
      have interval := (abs_le.mp measured).1
      dsimp only
      rw [if_pos (by linarith : cell b<dyadic i b)]
      norm_num

theorem enough (n : ℕ) : Robust n (sites (instanceFor true n)+2) := by
  let F := instanceFor true n
  have yes := (LastSymbolControl.improves_iff (LastSymbolControl.input true n)).mpr (by simp)
  apply (distinguish_iff _ _).mpr
  apply lt_of_lt_of_le _ (VerifierReadoutPrecision.spin_gap F yes)
  change 2*(1/(2:ℚ)^(sites F+2)) < 1/2^(sites F)
  rw [pow_add]
  have hp : (0:ℚ)<2^(sites F) := by positivity
  rw [mul_one_div]
  apply (div_lt_div_iff₀ (by positivity) hp).mpr
  nlinarith only [hp]

/-- A necessary bit count for a one-cell absolute error specification. The
known no signal is zero even when the reader knows both possible inputs. -/
theorem required (n b : ℕ) (works : Robust n b) :
    (order (instanceFor true n):ℝ)^3/2097152 < ((b:ℝ)-1)*Real.log 2 := by
  let F := instanceFor true n
  have need : (2:ℝ)*(1/(2:ℝ)^b) < (record F:ℝ) := by
    have rat : (2:ℚ)*(1/(2:ℚ)^b)<record F := (distinguish_iff n b).mp works
    have lifted := (Rat.cast_lt (K:=ℝ)).mpr rat
    push_cast at lifted
    exact lifted
  rw [VerifierReadoutPrecision.record_eq_probability] at need
  have eqBound := VerifierThermalDefects.equilibrium F (z:=1/2) (by norm_num) (by norm_num)
  have bound := eqBound.trans (VerifierThermalDefects.power_le_exp ((order F)^3)
    (by norm_num : (1/2:ℝ)^16/32≤1))
  have digits : Real.exp ((1-(b:ℝ))*Real.log 2)=2*((1:ℝ)/2^b) := by
    rw [sub_mul,one_mul,Real.exp_sub,Real.exp_log (by norm_num),Real.exp_nat_mul,Real.exp_log (by norm_num)]
    ring
  have e := Real.exp_lt_exp.mp ((digits.trans_lt need).trans_le bound)
  push_cast at e
  change (order F:ℝ)^3/2097152 < ((b:ℝ)-1)*Real.log 2
  linarith only [e]

/-- At least one hundred trillion fractional binary places are necessary on
these two 100-bit inputs. The conclusion concerns fixed absolute accuracy. -/
theorem hundred_bits (b : ℕ) (works : Robust 99 b) : 10^14≤b := by
  have h := required 99 b works
  let F := instanceFor true 99
  have size := LastSymbolReadout.input_scale (LastSymbolControl.input true 99)
  have len := LastSymbolControl.input_length true 99
  have lower : 640*100^2≤order F :=
    (congrArg (fun k : ℕ => 640*k^2) len).symm.le.trans size
  have castSize : (640*100^2:ℝ)≤order F := by exact_mod_cast lower
  have cube := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤640*100^2) castSize 3
  change (order F:ℝ)^3/2097152 < ((b:ℝ)-1)*Real.log 2 at h
  have coef : Real.log 2<1 := Real.log_two_lt_d9.trans (by norm_num)
  have logPos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have upper := mul_le_mul_of_nonneg_left coef.le (Nat.cast_nonneg b)
  have digits : (10:ℝ)^14≤b := by nlinarith only [h,cube,upper,logPos]
  exact_mod_cast digits

end PhysicalPnp.LastSymbolPrecision
