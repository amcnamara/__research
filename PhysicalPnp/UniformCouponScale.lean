import PhysicalPnp.IsingPatchDefectCosts
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
Numerical calibration for a uniform sequence of independent site choices.
Each of five consecutive windows has `s/160` choices. The complete interval
uses at most one thirty-second of the total site count. The late-time
inequality below takes a separately established observation bound as input.
-/

namespace PhysicalPnp.UniformCouponScale

def window (s : ℕ) := s / 160
def horizon (s : ℕ) := 5 * window s

theorem small_window (s : ℕ) : 32*horizon s ≤ s := by unfold horizon window; omega

theorem ratio (s : ℕ) (hs : 320 ≤ s) : s ≤ 320*window s := by unfold window; omega

private theorem geometric (a : ℝ) (hi : a ≤ 1) (m : ℕ) :
    (1-a)^m * (1+(m:ℝ)*a) ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have residual : 0 ≤ ((m:ℝ)+1)*a^2 := by positivity
    have step : (1-a)*(1+((m:ℝ)+1)*a) ≤ 1+(m:ℝ)*a := by nlinarith only [residual]
    rw [pow_succ,Nat.cast_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left step (pow_nonneg (sub_nonneg.mpr hi) _)).trans ih

/-- A named site is drawn at least once with at least this probability in
one window. The samples are uniform with replacement. -/
theorem site_probability {s : ℕ} (hs : 320 ≤ s) :
    1/321 ≤ 1-(1-(1:ℝ)/s)^(window s) := by
  have pos : 0 < (s:ℝ) := by exact_mod_cast (by omega : 0 < s)
  have size : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have prob := (div_le_one pos).mpr size
  have tpos := pow_nonneg (sub_nonneg.mpr prob) (window s)
  have bound := geometric (1/(s:ℝ)) prob (window s)
  have rel : (s:ℝ) ≤ 320*(window s:ℝ) := by exact_mod_cast ratio s hs
  have odds : 1/320 ≤ (window s:ℝ) * (1/(s:ℝ)) := by
    rw [← mul_div_assoc, mul_one]
    exact (div_le_div_iff₀ (by norm_num) pos).mpr (by linarith)
  have weaker := (mul_le_mul_of_nonneg_left (add_le_add_left odds 1) tpos).trans bound
  linarith only [weaker]

theorem sites_count (N : ℕ) : 5*IsingPatchDefects.Count N ≤ Fintype.card (IsingPatchLayout.Spin N) := by
  have h := Fintype.card_le_of_injective _ (IsingPatchDefects.disjoint N)
  simpa only [Fintype.card_prod,Fintype.card_fin,Nat.mul_comm] using h

theorem verifier_sites (F : LocalReferenceSpin.Formula d) :
    320 ≤ Fintype.card (IsingPatchLayout.Spin (IsingTwoTrackVerifier.order F)) := by
  have p : 0 < IsingPatchDefects.size F := by unfold IsingPatchDefects.size; omega
  have size : 1 ≤ (IsingPatchDefects.size F)^6 := Nat.succ_le_of_lt (pow_pos p _)
  have blocks := IsingPatchDefects.count_from_formula F
  have sites := sites_count (IsingTwoTrackVerifier.order F)
  omega

theorem verifier_order (F : LocalReferenceSpin.Formula d) : 4 ≤ IsingTwoTrackVerifier.order F := by
  have p : 0 < IsingPatchDefects.size F := by unfold IsingPatchDefects.size; omega
  have size : 1 ≤ (IsingPatchDefects.size F)^2 := Nat.succ_le_of_lt (pow_pos p _)
  have order := IsingPatchDefects.order_from_formula F
  omega

/-- The single-site heat-bath floor and the five window-coverage factors
give a constant per-cross survival factor on every compiled verifier. -/
theorem late_factor (s N : ℕ) (hs : 320 ≤ s) :
    (1-(1/17:ℝ)^5 * (1-(1-(1:ℝ)/s)^(window s))^5)^(IsingPatchDefects.Count N) ≤
      (1-(1/(17*321:ℝ))^5)^(N^3) := by
  let hit : ℝ := 1-(1-(1:ℝ)/s)^(window s)
  have one : (1:ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
  have step : (1:ℝ)/s ≤ 1 := (div_le_one (by positivity : 0 < (s:ℝ))).mpr one
  have lower : (1/321:ℝ) ≤ hit := site_probability hs
  have hi : hit ≤ 1 := sub_le_self _ (pow_nonneg (sub_nonneg.mpr step) _)
  have lo : 0 ≤ hit := le_trans (by norm_num : (0:ℝ) ≤ 1/321) lower
  have min : (1/(17*321:ℝ)) ≤ 1/17*hit := by linarith only [lower]
  have max : (1/17:ℝ)*hit ≤ 1 := calc
    _ ≤ (1/17:ℝ)*1 := mul_le_mul_of_nonneg_left hi (by norm_num)
    _ ≤ 1 := by norm_num
  have pos : 0 ≤ 1/17*hit := by positivity
  change (1-(1/17:ℝ)^5*hit^5)^(IsingPatchDefects.Count N) ≤ _
  rw [← mul_pow,show IsingPatchDefects.Count N=N^3 by unfold IsingPatchDefects.Count; ring]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_one₀ pos max))
  exact sub_le_sub_left (pow_le_pow_left₀ (by norm_num) min 5) 1

/-- This implication accounts for both the early chance and the union bound
over late observations. The exponential uses the physical patch order. -/
theorem time_required {N T : ℕ} (large : 4 ≤ N)
    (success : (2:ℝ)/3 ≤ 1/(2:ℝ)^N + ((T:ℝ)+1)*(1-(1/(17*321:ℝ))^5)^(N^3)) :
    (1/2:ℝ)*Real.exp ((N:ℝ)^3/(17*321:ℝ)^5) ≤ (T:ℝ)+1 := by
  let c : ℝ := (1/(17*321:ℝ))^5
  have high : (16:ℝ) ≤ 2^N := calc
    _ = (2:ℝ)^4 := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) large
  have early := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 16) high
  have expStep : 1-c ≤ Real.exp (-c) := by linarith only [Real.add_one_le_exp (-c)]
  have survive := pow_le_pow_left₀ (show 0 ≤ 1-c by norm_num [c]) expStep (N^3)
  rw [← Real.exp_nat_mul] at survive
  have calibrated : (1-c)^(N^3) ≤ Real.exp (-((N:ℝ)^3/(17*321:ℝ)^5)) := by
    convert survive using 2
    push_cast
    unfold c
    ring
  have final := mul_le_mul_of_nonneg_left calibrated (by positivity : 0 ≤ (T:ℝ)+1)
  have rest : (1/2:ℝ) ≤ ((T:ℝ)+1)*Real.exp (-((N:ℝ)^3/(17*321:ℝ)^5)) := by
    change (2:ℝ)/3 ≤ _ + ((T:ℝ)+1)*(1-c)^(N^3) at success
    linarith only [early,final,success]
  rw [Real.exp_neg] at rest
  exact (le_div_iff₀ (Real.exp_pos _)).mp (by simpa only [div_eq_mul_inv] using rest)

end PhysicalPnp.UniformCouponScale
