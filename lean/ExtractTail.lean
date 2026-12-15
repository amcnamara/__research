import ExtractClock
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.MonotoneConvergence

/-! The clock hypothesis is precisely a success probability and a finite
conditional mean. Use the prefix cylinder for success by t, and charge
a tick exactly on tapes still running after i steps. No global timeout
is needed for this equivalence. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Reader

open Filter Topology
variable {P J S W : Type} [Fintype J] [DecidableEq J] [Fintype S]
variable (R : Reader P) (p : S → Word J → Bit → P) (E : W → Word J) (X : S → Finset W)

def wins (t : ℕ) : ℝ :=
  𝔼 s, 𝔼 h, ind (Forced E (X s) h) * (𝔼 z, 𝔼 a : Bits t,
    ind (R.run (p s h z) t a = some (z + vote E (X s) h)))

def unfinished (t : ℕ) : ℝ :=
  𝔼 s, 𝔼 h, ind (Forced E (X s) h) * (𝔼 z, 𝔼 a : Bits t,
    ind (R.run (p s h z) t a = none))

theorem unfinished_nn (t : ℕ) : 0 ≤ R.unfinished p E X t :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => mul_nonneg (ind_nn _)
    (expect_nonneg fun _ _ => expect_nonneg fun _ _ => ind_nn _)

theorem wins_mono : Monotone (R.wins p E X) := by
  intro t u h
  apply expect_le_expect
  intro s _
  apply expect_le_expect
  intro m _
  apply mul_le_mul_of_nonneg_left _ (ind_nn _)
  apply expect_le_expect
  intro z _
  rw [← cut_uniform h (fun w =>
    ind (R.run (p s m z) t w = some (z + vote E (X s) m)))]
  exact expect_le_expect fun a _ => ind_mono (R.stable _ h a _)

theorem wins_le (t : ℕ) : R.wins p E X t ≤ mass E X := by
  apply expect_le_expect
  intro s _
  apply expect_le_expect
  intro h _
  apply mul_le_of_le_one_right (ind_nn _)
  apply expect_le univ_nonempty
  intro z _
  apply expect_le univ_nonempty
  intro w _
  unfold ind
  split <;> norm_num

theorem charge_tape (a : P) (t : ℕ) :
    (𝔼 w : Bits t, R.ticks a w) =
      ∑ i ∈ range t, 𝔼 w : Bits i, ind (R.run a i w = none) := by
  rw [← Fin.sum_univ_eq_sum_range]
  unfold ticks
  rw [expect_sum_comm]
  exact sum_congr rfl fun i _ =>
    cut_uniform i.isLt.le (fun w => ind (R.run a i.val w = none))

theorem cost_sum (t : ℕ) : R.cost p E X t = ∑ i ∈ range t, R.unfinished p E X i := by
  unfold cost unfinished spent
  simp_rw [charge_tape,expect_sum_comm,mul_sum,expect_sum_comm]

theorem raw_formula (z a : Bit) (r : Option Bit) :
    raw z r * sign a = 2*ind (r = some (z+a)) + ind (r=none) - 1 := by
  cases r with
  | none => simp [ind,raw]
  | some b =>
    rcases cases_bit a with rfl|rfl <;> rcases cases_bit z with rfl|rfl <;>
      rcases cases_bit b with rfl|rfl <;> simp [ind,raw,sign] <;> norm_num

theorem decompose (t : ℕ) : R.correlation p E X t =
    2*R.wins p E X t + R.unfinished p E X t - mass E X := by
  unfold correlation score mean wins unfinished mass
  simp_rw [expect_mul,raw_formula,expect_sub_distrib,expect_add_distrib,
    ← mul_expect,Fintype.expect_const,mul_sub,mul_add,mul_one]
  simp_rw [mul_left_comm (ind _) 2]
  simp_rw [expect_sub_distrib,expect_add_distrib,← mul_expect]

#print axioms cost_sum
#print axioms decompose

/-- Conditional probabilities on the actual forced law. The mean clock
is the sum of survival probabilities, including the test at time zero. -/
def stopped (t : ℕ) := R.wins p E X t / mass E X
def tail (t : ℕ) := R.unfinished p E X t / mass E X

structure Conditional (δ B : ℝ) : Prop where
  present : 0 < mass E X
  success : ∃ a : ℝ, (1+δ)/2 ≤ a ∧ Tendsto (R.stopped p E X) atTop (𝓝 a)
  time : ∃ b : ℝ, b ≤ B ∧ HasSum (R.tail p E X) b

theorem tail_nn (t : ℕ) : 0 ≤ R.tail p E X t :=
  div_nonneg (R.unfinished_nn p E X t) (mass_nn E X)

theorem clock_sum (t : ℕ) :
    (∑ i ∈ range t, R.tail p E X i) = R.cost p E X t / mass E X := by
  unfold tail
  simp_rw [cost_sum,div_eq_mul_inv,Finset.sum_mul]

theorem total_clock (h : 0 < mass E X) (B : ℝ) :
    (∀ t, R.cost p E X t ≤ B*mass E X) ↔
      ∃ b : ℝ, b ≤ B ∧ HasSum (R.tail p E X) b := by
  constructor
  · intro hu
    have hh (n : ℕ) : (∑ i ∈ range n, R.tail p E X i) ≤ B := by
      rw [clock_sum]
      exact (div_le_iff₀ h).mpr (hu n)
    have hs := summable_of_sum_range_le (R.tail_nn p E X) hh
    exact ⟨_,le_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall hh),hs.hasSum⟩
  · rintro ⟨b,hb,hs⟩ t
    rw [← div_le_iff₀ h,← clock_sum]
    exact (hs.summable.sum_le_tsum _ (fun i _ => R.tail_nn p E X i)).trans
      (hs.tsum_eq.trans_le hb)

theorem success_limit : ∃ a : ℝ, Tendsto (R.stopped p E X) atTop (𝓝 a) := by
  have hm : Monotone (R.stopped p E X) :=
    fun _ _ h => div_le_div_of_nonneg_right (R.wins_mono p E X h) (mass_nn E X)
  have hb : BddAbove (Set.range (R.stopped p E X)) := by
    refine ⟨mass E X / mass E X,?_⟩
    rintro _ ⟨t,rfl⟩
    exact div_le_div_of_nonneg_right (R.wins_le p E X t) (mass_nn E X)
  exact ⟨_,tendsto_atTop_ciSup hm hb⟩

theorem score_limit (h : 0 < mass E X) {a b : ℝ}
    (ha : Tendsto (R.stopped p E X) atTop (𝓝 a)) (hb : HasSum (R.tail p E X) b) :
    Tendsto (R.correlation p E X) atTop (𝓝 ((2*a-1)*mass E X)) := by
  have hw := (((ha.const_mul 2).add hb.summable.tendsto_atTop_zero).sub
    (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (mass E X)
  rw [add_zero] at hw
  apply hw.congr'
  refine Eventually.of_forall fun t => ?_
  change (2*(R.wins p E X t / mass E X) + R.unfinished p E X t / mass E X - 1) *
    mass E X = R.correlation p E X t
  rw [decompose]
  field_simp

theorem lower_iff {a c : ℝ} {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 a)) :
    (∀ t : ℕ, ∀ ε : ℝ, 0 < ε → ∃ u ≥ t, c ≤ f u + ε) ↔ c ≤ a := by
  constructor
  · intro good
    by_contra! hn
    have hmid := (tendsto_order.mp h).2 ((c+a)/2) (by linarith)
    obtain ⟨n,hs⟩ := eventually_atTop.1 hmid
    obtain ⟨u,hu,he⟩ := good n ((c-a)/2) (by linarith)
    exact (by linarith [hs u hu] : False)
  · intro ha t ε he
    have hmid := (tendsto_order.mp h).1 (c-ε) (by linarith)
    obtain ⟨u,hu,hw⟩ := (hmid.and (eventually_ge_atTop t)).exists
    exact ⟨u,hw,by linarith⟩

theorem conditional_iff (h : 0 < mass E X) (δ B : ℝ) :
    R.Conditional p E X δ B ↔ R.Performance p E X δ B := by
  constructor
  · rintro ⟨_,⟨a,ha,h₁⟩,⟨b,hb,h₂⟩⟩
    refine ⟨(lower_iff (R.score_limit p E X h h₁ h₂)).mpr ?_,
      (R.total_clock p E X h B).mpr ⟨b,hb,h₂⟩⟩
    exact mul_le_mul_of_nonneg_right (by linarith) h.le
  · intro perf
    obtain ⟨a,ha⟩ := R.success_limit p E X
    obtain ⟨b,hb,hℓ⟩ := (R.total_clock p E X h B).mp perf.clock
    have ht := (lower_iff (R.score_limit p E X h ha hℓ)).mp perf.bias
    have h' := le_of_mul_le_mul_right ht h
    exact ⟨h,⟨a,by linarith,ha⟩,⟨b,hb,hℓ⟩⟩

#print axioms conditional_iff

end Reader
end
end PublicExtraction
