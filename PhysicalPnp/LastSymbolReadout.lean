import PhysicalPnp.UniformVerifierSearch
import PhysicalPnp.ImprovementTrace
import PhysicalPnp.LastSymbolControl

/-! Two equal-length last-bit inputs, zero witness allowance, and a provably
optimal native deadline. Even the best randomized processing of the whole
improvement-bit trace has vanishing advantage at any polynomial deadline. -/

namespace PhysicalPnp.LastSymbolReadout

open IsingTwoTrackVerifier (order State)
open VerifierScheduledDefects (Better)
open IsingImprovement (reference)
open LastSymbolControl (input formula)
open UniformVerifierSearch (scan success miss)
open Filter Topology

noncomputable section

abbrev instanceFor (b : Bool) (n : ℕ) := formula (input b n)

def observation (b : Bool) (n t : ℕ) (read : List Bool → ℝ) :=
  let F := instanceFor b n
  ImprovementTrace.observe (scan F) (Better F) t read (reference F)

def Feasible (n t : ℕ) (err : ℝ) :=
  ∃ read : List Bool → ℝ, (∀ l, 0≤read l ∧ read l≤1) ∧
    observation false n t read ≤ err ∧ 1-err ≤ observation true n t read

theorem no_trace (n t : ℕ) (read : List Bool → ℝ) :
    observation false n t read = read (List.replicate (t+1) false) := by
  apply ImprovementTrace.false_trace
  intro y improved
  have wrong := (LastSymbolControl.improves_iff (input false n)).mp ⟨y,improved⟩
  simp at wrong

private theorem same_test (n t : ℕ) (err : ℝ) : Feasible n t err ↔
    ImprovementTrace.Feasible (scan (instanceFor true n)) (Better (instanceFor true n)) t
      (reference (instanceFor true n)) err := by
  unfold Feasible ImprovementTrace.Feasible
  simp only [no_trace]
  rfl

/-- The two inputs differ at their last bit and have the same lattice order.
The observer can use any common function of the complete bit trace. -/
theorem decision_error (n t : ℕ) {err : ℝ} (lo : 0≤err) (hi : err≤1) :
    Feasible n t err ↔ (1-success (instanceFor true n) t)/(2-success (instanceFor true n) t) ≤ err := by
  exact (same_test n t err).trans (ImprovementTrace.minimax _ _ _ _ lo hi)

theorem half_needed (n t : ℕ) : Feasible n t (1/3) ↔ 1/2≤success (instanceFor true n) t :=
  (same_test n t _).trans (ImprovementTrace.one_third _ _ _ _)

theorem input_scale (x : Word) : 640*x.length^2 ≤ order (formula x) := by
  apply le_trans _ (LastSymbolControl.order_lower x)
  nlinarith

private theorem sample_scale (n : ℕ) : 640*(n+1)^2 ≤ order (instanceFor true n) :=
  (congrArg (fun k : ℕ => 640*k^2) (LastSymbolControl.input_length true n)).symm.le.trans (input_scale _)

private theorem order_index (n : ℕ) : n≤order (instanceFor true n) := by
  have h := sample_scale n
  nlinarith only [h,Nat.zero_le (n^2)]

theorem polynomial_limit (p : Polynomial ℕ) :
    Tendsto (fun n => success (instanceFor true n) (p.eval (n+1))) atTop (𝓝 0) := by
  have bound := UniformVerifierSearch.polynomial_limit (instanceFor true) order_index (p.comp (Polynomial.X+1))
  apply bound.congr
  intro n
  apply congrArg (success (instanceFor true n))
  simp

/-- For all sufficiently long inputs, no such two-sided threshold-bit decision
has error at most 1/3 on both members, under any given polynomial update budget. -/
theorem polynomial_decision_fails (p : Polynomial ℕ) :
    ∀ᶠ n in atTop, ¬Feasible n (p.eval (n+1)) (1/3) := by
  have rare := (polynomial_limit p).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [rare] with n hn
  exact fun yes => (not_le_of_gt hn) ((half_needed _ _).mp yes)

private theorem tail_exp (N : ℕ) : miss^(N^3) ≤ Real.exp (-((N:ℝ)^3/(17*321:ℝ)^5)) := by
  let c : ℝ := (1/(17*321:ℝ))^5
  have step : 1-c ≤ Real.exp (-c) := by linarith only [Real.add_one_le_exp (-c)]
  have power := pow_le_pow_left₀ (show 0≤1-c by norm_num [c]) step (N^3)
  rw [← Real.exp_nat_mul] at power
  convert power using 2
  push_cast
  unfold c
  ring

private theorem time_from_half (F : LocalReferenceSpin.Formula d) (t : ℕ) (yes : 1/2≤success F t) :
    (7/16:ℝ)*Real.exp ((order F:ℝ)^3/(17*321:ℝ)^5) ≤ t := by
  have hit := yes.trans (UniformVerifierSearch.first_hit F t)
  have early : (1:ℝ)/(2:ℝ)^(order F)≤1/16 := by
    apply one_div_le_one_div_of_le (by norm_num)
    calc
      _ = (2:ℝ)^4 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (UniformCouponScale.verifier_order F)
  have late := mul_le_mul_of_nonneg_left (tail_exp (order F)) (Nat.cast_nonneg t)
  have keep : (7/16:ℝ)≤t*Real.exp (-((order F:ℝ)^3/(17*321:ℝ)^5)) := by linarith only [hit,early,late]
  rw [Real.exp_neg] at keep
  apply (le_div_iff₀ (Real.exp_pos _)).mp
  simpa only [div_eq_mul_inv] using keep

/-- The length is n+1. Here the classical decision deadline is n+2, proven
unimprovable for this tape. The physical observation bound grows exponentially
in the sixth power of the raw word length. -/
theorem decision_time (n t : ℕ) (works : Feasible n t (1/3)) :
    (7/16:ℝ)*Real.exp ((640*((n:ℝ)+1)^2)^3/(17*321:ℝ)^5) ≤ t := by
  apply le_trans _ (time_from_half (instanceFor true n) t ((half_needed _ _).mp works))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  have size := sample_scale n
  have realSize : 640*((n:ℝ)+1)^2 ≤ (order (instanceFor true n):ℝ) := by exact_mod_cast size
  exact pow_le_pow_left₀ (by positivity : 0≤640*((n:ℝ)+1)^2) realSize 3

/-- A pair of 100-bit words: at least 10^23 uniform one-spin updates are
needed for this shared threshold-bit reader to achieve two-sided error 1/3. -/
theorem hundred_bits (t : ℕ) (works : Feasible 99 t (1/3)) : 10^23≤t := by
  let e : ℝ := (640*((99:ℝ)+1)^2)^3/(17*321:ℝ)^5
  have scale : 78*Real.log 2≤e := by
    dsimp only [e]
    linarith only [Real.log_two_lt_d9]
  have power : (2:ℝ)^78≤Real.exp e := by
    calc
      _ = Real.exp ((78:ℝ)*Real.log 2) := by
        rw [show (78:ℝ)=(78:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log (by norm_num)]
      _ ≤ _ := Real.exp_le_exp.mpr scale
  have h := (mul_le_mul_of_nonneg_left power (by norm_num : (0:ℝ)≤7/16)).trans (decision_time 99 t works)
  exact_mod_cast (le_trans (by norm_num : (10:ℝ)^23≤(7/16)*2^78) h)

end
end PhysicalPnp.LastSymbolReadout
