import PhysicalPnp.ThermalDecision
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp

/-! A polynomial cooling schedule with constant retention at every stage.
Rejection without a mechanism to renew samples pays the product of all retentions. -/

namespace PhysicalPnp.Cooling

open Gibbs

/-- Multiply the previous fugacity by this number at each stage. -/
def multiplier (C : ℕ) : ℚ := 1 - 1 / (2 * (C : ℚ))

def stages (C bits : ℕ) : ℕ := 2 * C * (bits + 2)

private theorem dose {C : ℕ} (hc : 0 < C) :
    0 < (1 : ℚ) / (2 * C) ∧ 1 / (2 * (C : ℚ)) ≤ 1 / 2 := by
  have h : (1 : ℚ) ≤ C := by exact_mod_cast hc
  exact ⟨by positivity, (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

theorem multiplier_pos {C : ℕ} (hc : 0 < C) : 0 < multiplier C := by
  unfold multiplier
  linarith [(dose hc).2]

theorem one_step_retention {C e : ℕ} (hc : 0 < C) (bound : e ≤ C) :
    1 / 2 ≤ multiplier C ^ e := by
  have bern := one_add_mul_sub_le_pow (a := multiplier C) (by linarith [multiplier_pos hc]) e
  have loss : (e : ℚ) * (1 / (2 * C)) ≤ 1 / 2 := by
    rw [mul_one_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    have he : (e : ℚ) ≤ C := by exact_mod_cast bound
    linarith
  dsimp [multiplier] at bern ⊢
  linarith only [bern, loss]

private theorem block_cools {C : ℕ} (hc : 0 < C) : multiplier C ^ (2 * C) ≤ 1 / 2 := by
  let x : ℚ := 1 / (2 * (C : ℚ))
  have hx : 0 ≤ x := (dose hc).1.le
  have mul_x : ((2 * C : ℕ) : ℚ) * x = 1 := by
    dsimp [x]
    push_cast
    field_simp
  have bern := one_add_mul_sub_le_pow (a := 1 + x) (by linarith) (2 * C)
  have grow : 2 ≤ (1 + x) ^ (2 * C) := by
    norm_num only [add_sub_cancel_left, mul_x] at bern
    linarith
  have cancel : multiplier C ^ (2 * C) * (1 + x) ^ (2 * C) ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (mul_nonneg (multiplier_pos hc).le (by linarith))
    change (1 - x) * (1 + x) ≤ 1
    nlinarith [sq_nonneg x]
  have := mul_le_mul_of_nonneg_left grow (pow_nonneg (multiplier_pos hc).le (2 * C))
  linarith

theorem target_reached {C : ℕ} (hc : 0 < C) (bits : ℕ) :
    multiplier C ^ stages C bits ≤ Thermal.fugacity bits := by
  rw [stages, pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg (multiplier_pos hc).le _) (block_cools hc) (bits + 2)).trans_eq
  rw [one_div_pow, Thermal.fugacity, pow_add]
  norm_num

/-- Exact conditional retention between two consecutive equilibrium laws. A particle
of energy E is kept with probability multiplier^E without changing its configuration. -/
def retention {A : Type*} [Fintype A] (E : A → ℕ) (C k : ℕ) : ℚ :=
  partition E (multiplier C ^ (k + 1)) / partition E (multiplier C ^ k)

/-- Filter a particle drawn from the old law with an energy-dependent coin.
The surviving mass at each configuration is the new equilibrium law times one constant. -/
theorem reweight {A : Type*} [Fintype A] [Nonempty A] (E : A → ℕ) {C : ℕ}
    (hc : 0 < C) (k : ℕ) (a : A) :
    (multiplier C ^ k) ^ E a / partition E (multiplier C ^ k) * multiplier C ^ E a =
      (multiplier C ^ (k + 1)) ^ E a / partition E (multiplier C ^ (k + 1)) *
        retention E C k := by
  have nz := (partition_pos E (pow_pos (multiplier_pos hc) (k+1))).ne'
  rw [retention, div_mul_div_cancel₀ nz]
  rw [pow_succ (multiplier C) k, mul_pow, div_mul_eq_mul_div]

theorem retention_bound {A : Type*} [Fintype A] [Nonempty A] (E : A → ℕ)
    {C : ℕ} (hc : 0 < C) (budget : ∀ a, E a ≤ C) (k : ℕ) :
    1 / 2 ≤ retention E C k := by
  apply (le_div_iff₀ (partition_pos E (pow_pos (multiplier_pos hc) k))).mpr
  unfold partition
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  rw [pow_succ (multiplier C) k, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left (one_step_retention hc (budget a))
    (pow_nonneg (pow_nonneg (multiplier_pos hc).le _) _)

/-- Probability of a uniformly chosen representative surviving all filters.
Multiplication uses the conditional probability at each stage, without independence between stages. -/
theorem retention_product {A : Type*} [Fintype A] [Nonempty A] (E : A → ℕ) {C : ℕ}
    (hc : 0 < C) (k : ℕ) :
    (∏ j ∈ Finset.range k, retention E C j) =
      partition E (multiplier C ^ k) / (Fintype.card A : ℚ) := by
  induction k with
  | zero => simp [partition, (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := A)).ne' : (Fintype.card A : ℚ) ≠ 0)]
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, retention]
    have nz := (partition_pos E (pow_pos (multiplier_pos hc) k)).ne'
    field_simp
    ring

theorem verifier_schedule (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p) :
    let t := p+p+1
    let C := Verification.terms t
    let z := multiplier C ^ stages C (Thermal.indexBits V s t)
    (∀ k, 1 / 2 ≤ retention (@Thermal.cost V x s t) C k) ∧
    (Thermal.Accepts V x s p → Thermal.meanAt V x s t z ≤ 1 / 4) ∧
    (¬ Thermal.Accepts V x s p → 1 ≤ Thermal.meanAt V x s t z) := by
  dsimp only
  let t := p+p+1
  have hc : 0 < Verification.terms t := Nat.succ_pos _
  letI : Nonempty (Thermal.Configuration V s t) :=
    ⟨Thermal.encodeWord [] (Nat.zero_le _),
      Verification.build V.signalRule (Verification.initialWindow (Verification.loadPair V.device x []) 0 t)⟩
  refine ⟨retention_bound _ hc (fun a => Verification.energy_le_term_count ..), ?_⟩
  exact Thermal.decision_bands V x s p total (pow_pos (multiplier_pos hc) _) (target_reached hc _)

theorem polynomial_stage_count (V : Machine) (s clock : Polynomial ℕ) (n : ℕ) :
    stages (Verification.terms (clock.eval n)) (Thermal.indexBits V (s.eval n) (clock.eval n)) =
    (2 * ((clock + 1)^2 + 1) *
      (s + 1 + Polynomial.C (Fintype.card V.Site) * (clock + 1)^2 + 2)).eval n := by
  simp [stages, Verification.terms, Thermal.indexBits, Polynomial.eval_pow]

private theorem partition_le_witnesses (V : Machine) (x : Word) (s t : ℕ) {z : ℚ}
    (hz : 0 ≤ z) (le_one : z ≤ 1) :
    partition (@Thermal.cost V x s t) z ≤
      (Fintype.card (Thermal.Certificate s) : ℚ) +
      (Fintype.card (Thermal.Configuration V s t) : ℚ) * z := by
  classical
  let honest (c : Thermal.Certificate s) := Verification.build V.signalRule
    (Verification.initialWindow (Verification.loadPair V.device x (Thermal.word c)) 0 t)
  have point (c : Thermal.Certificate s) (h : Verification.History V.Site t) :
      z ^ Thermal.cost V x (c,h) ≤ (if h = honest c then 1 else 0) + z := by
    by_cases same : h = honest c
    · simp only [if_pos same]
      exact (pow_le_one₀ hz le_one).trans (by linarith)
    · have positive : Thermal.cost V x (c,h) ≠ 0 := by
        intro zero
        exact same ((Verification.check_iff_build ..).mp ((Verification.energy_zero_iff ..).mp zero).1)
      simp only [if_neg same, zero_add]
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero positive
      rw [hj, pow_succ]
      exact mul_le_of_le_one_left hz (pow_le_one₀ hz le_one)
  unfold partition
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ c : Thermal.Certificate s, ∑ h : Verification.History V.Site t,
          ((if h = honest c then 1 else 0) + z) :=
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun h _ => point c h
    _ = _ := by
      rw [show Fintype.card (Thermal.Configuration V s t) = _ from Fintype.card_prod ..]
      simp [Finset.sum_add_distrib, Nat.cast_mul]
      ring

/-- End-to-end attrition when uniform particles are only rejected, with no renewal.
The bound holds for arbitrary inputs and all witness bounds, even when every witness accepts. -/
theorem verifier_survival (V : Machine) (x : Word) (s t : ℕ) :
    let C := Verification.terms t
    let K := stages C (Thermal.indexBits V s t)
    (∏ j ∈ Finset.range K, retention (@Thermal.cost V x s t) C j) ≤
      5 / (4 * (Fintype.card V.Site : ℚ) ^ ((t + 1)^2)) := by
  let C := Verification.terms t
  let B := Thermal.indexBits V s t
  let z := multiplier C ^ stages C B
  let W : ℚ := Fintype.card (Thermal.Certificate s)
  let H : ℚ := (Fintype.card V.Site : ℚ) ^ ((t + 1)^2)
  let N : ℚ := Fintype.card (Thermal.Configuration V s t)
  have hc : 0 < C := Nat.succ_pos _
  have warm : 0 < z := pow_pos (multiplier_pos hc) _
  have cold : z ≤ Thermal.fugacity B := target_reached hc _
  have cap : z ≤ 1 := by
    apply cold.trans
    unfold Thermal.fugacity
    have : (1 : ℚ) ≤ 2 ^ B := one_le_pow₀ (by norm_num)
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  have pbound : partition (@Thermal.cost V x s t) z ≤ W + 1/4 := by
    refine (partition_le_witnesses V x s t warm.le cap).trans (add_le_add_left ?_ _)
    exact (mul_le_mul_of_nonneg_left cold (Nat.cast_nonneg _)).trans (Thermal.cold_budget V s t)
  have Wpos : 1 ≤ W := by
    haveI : Nonempty (Thermal.Certificate s) := ⟨Thermal.encodeWord [] (Nat.zero_le _)⟩
    change 1 ≤ (Fintype.card (Thermal.Certificate s) : ℚ)
    exact_mod_cast (show 1 ≤ Fintype.card (Thermal.Certificate s) from Fintype.card_pos)
  haveI : Nonempty V.Site := ⟨V.device.load false .blank⟩
  have Hpos : 0 < H := pow_pos (by exact_mod_cast Fintype.card_pos (α := V.Site)) _
  have nsplit : N = W*H := by
    dsimp [N,W,H,Thermal.Configuration]
    simp [Fintype.card_prod]
  dsimp only
  rw [retention_product _ hc]
  change partition (@Thermal.cost V x s t) z / N ≤ 5 / (4 * H)
  rw [nsplit, div_le_div_iff₀ (mul_pos (by linarith) Hpos) (by positivity)]
  calc
    _ ≤ (W+1/4)*(4*H) := mul_le_mul_of_nonneg_right pbound (by positivity)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right Wpos Hpos.le]

end PhysicalPnp.Cooling
