import Std.Sat.CNF.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Bounded-range observations, independent Bernoulli readout of SAT, and the
algebraic content of a preparation-uncertainty bound. -/

namespace PhysicalPnp.Precision

noncomputable section

abbrev Probability := Set.Icc (0 : ℝ) 1

/-- Each coordinate admits any error up to and including the stated radius. -/
def Within {d : ℕ} (radius : ℝ) (center reading : Fin d → ℝ) : Prop :=
  ∀ j, |center j - reading j| ≤ radius

/-- Queries may be chosen after the message has been encoded. The probability
is over private readout randomness for the particular reading and query. -/
def RobustAnswers {M Q : Type*} {d : ℕ} (radius : ℝ) (encode : M → Fin d → ℝ)
    (answer : M → Q → Bool) (readout : (Fin d → ℝ) → Q → Probability) : Prop :=
  ∀ m y, Within radius (encode m) y → ∀ q,
    (1 / 2 : ℝ) < if answer m q then (readout y q : ℝ) else 1 - (readout y q : ℝ)

private theorem interval_cover {r x : ℝ} (hx : 0 ≤ x) (k : ℕ)
    (hmax : x ≤ 2 * ((k : ℝ) + 1) * r) :
    ∃ i : Fin (k + 1), |x - (2 * (i.val : ℝ) + 1) * r| ≤ r := by
  induction k with
  | zero =>
    refine ⟨0, abs_le.mpr ⟨?_, ?_⟩⟩ <;> norm_num at * <;> linarith
  | succ k ih =>
    by_cases h : x ≤ 2 * ((k : ℝ) + 1) * r
    · obtain ⟨i, hi⟩ := ih h
      exact ⟨i.castSucc, hi⟩
    · refine ⟨Fin.last (k + 1), abs_le.mpr ⟨?_, ?_⟩⟩ <;>
        push_cast at * <;> simp only [Fin.val_last, Nat.cast_add, Nat.cast_one] <;> linarith

/-- With K = k+1 closed error cells per axis, at most K^d different answer
profiles can be robustly queried. Injectivity is required of the profiles,
so the conclusion applies even if the encoder discards input information. -/
theorem robust_profile_capacity {M Q : Type*} [Fintype M] {d k : ℕ} {r : ℝ}
    (encode : M → Fin d → ℝ) (answer : M → Q → Bool)
    (readout : (Fin d → ℝ) → Q → Probability)
    (hbox : ∀ m j, 0 ≤ encode m j ∧ encode m j ≤ 2 * ((k : ℝ) + 1) * r)
    (hrobust : RobustAnswers r encode answer readout) (hprofiles : Function.Injective answer) :
    Fintype.card M ≤ (k + 1) ^ d := by
  classical
  have hood (m : M) (j : Fin d) :=
    interval_cover (hbox m j).1 k (hbox m j).2
  let bins (m : M) (j : Fin d) : Fin (k + 1) := (hood m j).choose
  let observe (b : Fin d → Fin (k + 1)) (j : Fin d) := (2 * ((b j).val : ℝ) + 1) * r
  have hnear (m : M) : Within r (encode m) (observe (bins m)) :=
    fun j => (hood m j).choose_spec
  have hbins : Function.Injective bins := by
    intro m m' h
    apply hprofiles
    funext q
    have h₁ := hrobust m (observe (bins m)) (hnear m) q
    have h₂ := hrobust m' (observe (bins m')) (hnear m') q
    rw [h] at h₁
    cases h₃ : answer m q <;> cases h₄ : answer m' q <;>
      simp_all only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective bins hbins

/-- A register that answers any requested bit of an n-bit witness must carry
all 2^n answer profiles even when it only returns one bit per request. -/
theorem witness_probe_bound {n d k : ℕ} {r : ℝ}
    (encode : (Fin n → Bool) → Fin d → ℝ) (readout : (Fin d → ℝ) → Fin n → Probability)
    (hbox : ∀ m j, 0 ≤ encode m j ∧ encode m j ≤ 2 * ((k : ℝ) + 1) * r)
    (hrobust : RobustAnswers r encode (fun m => m) readout) : 2 ^ n ≤ (k + 1) ^ d := by
  simpa [Fintype.card_fun] using
    robust_profile_capacity encode id readout hbox hrobust Function.injective_id

/-- A t-shot test on independent copies of one Bernoulli source. Each leaf
specifies its conditional probability of saying yes on that full transcript. -/
inductive ShotTest : ℕ → Type where
  | leaf (yes : Probability) : ShotTest 0
  | shot {t : ℕ} (miss hit : ShotTest t) : ShotTest (t + 1)

namespace ShotTest

def accept {t : ℕ} : ShotTest t → ℝ → ℝ
  | .leaf a, _ => a.val
  | .shot miss hit, p => (1 - p) * miss.accept p + p * hit.accept p

theorem accept_le_one {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (test : ShotTest t) :
    test.accept p ≤ 1 := by
  induction test with
  | leaf a => exact a.property.2
  | shot miss hit hm hh =>
    unfold accept
    linarith [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left hh hp.1]

/-- Exact ceiling at fixed false-positive probability. With no hits the
transcript is identical to the one produced by a source of probability zero. -/
theorem acceptance_frontier {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {t : ℕ} (test : ShotTest t) :
    test.accept p ≤ 1 - (1 - p) ^ t * (1 - test.accept 0) := by
  induction test with
  | leaf a => simp [accept]
  | @shot t miss hit hm _ =>
    simp only [accept, sub_zero, one_mul, zero_mul, add_zero, pow_succ]
    linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp.2),
      mul_le_mul_of_nonneg_left (hit.accept_le_one hp) hp.1]

private def certainYes : (t : ℕ) → ShotTest t
  | 0 => .leaf ⟨1, by simp⟩
  | t + 1 => .shot (certainYes t) (certainYes t)

private theorem certainYes_accept (t : ℕ) (p : ℝ) : (certainYes t).accept p = 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [certainYes, accept, ih]

/-- Say yes on any hit; on the all-miss transcript say yes with probability a. -/
def acceptOnHit (a : Probability) : (t : ℕ) → ShotTest t
  | 0 => .leaf a
  | t + 1 => .shot (acceptOnHit a t) (certainYes t)

theorem frontier_attained (a : Probability) (t : ℕ) (p : ℝ) :
    (acceptOnHit a t).accept p = 1 - (1 - p) ^ t * (1 - a.val) := by
  induction t with
  | zero => simp [acceptOnHit, accept]
  | succ t ih =>
    simp only [acceptOnHit, accept, certainYes_accept, ih, pow_succ]
    ring

/-- Two-sided error 1/3 requires the probability of seeing only misses to be at most 1/2. -/
theorem miss_probability_bound {t : ℕ} (test : ShotTest t) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hzero : test.accept 0 ≤ 1 / 3) (hpos : 2 / 3 ≤ test.accept p) :
    (1 - p) ^ t ≤ 1 / 2 := by
  have hf := test.acceptance_frontier hp
  have hweight := pow_nonneg (sub_nonneg.mpr hp.2) t
  linarith only [hf, hpos, mul_le_mul_of_nonneg_left hzero hweight]

/-- Distinguishing zero from p at two-sided error 1/3 requires t*p ≥ 1/2. -/
theorem shots_times_rate {t : ℕ} (test : ShotTest t) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hzero : test.accept 0 ≤ 1 / 3) (hpos : 2 / 3 ≤ test.accept p) :
    1 / 2 ≤ (t : ℝ) * p := by
  have hmiss := test.miss_probability_bound hp hzero hpos
  have hbernoulli := one_add_mul_sub_le_pow (a := 1 - p) (by linarith [hp.2]) t
  linarith

end ShotTest

/-- Fraction of all uniform assignments that satisfy a Boolean CNF. -/
def satRate {n : ℕ} (f : Std.Sat.CNF (Fin n)) : ℝ :=
  ((Finset.univ.filter (fun a : Fin n → Bool => f.eval a = true)).card : ℝ) / 2 ^ n

/-- The conjunction of one positive unit clause per variable. -/
def allTrueCNF (n : ℕ) : Std.Sat.CNF (Fin n) :=
  List.ofFn (fun i : Fin n => [(i, true)])

theorem allTrueCNF_models {n : ℕ} (a : Fin n → Bool) :
    (allTrueCNF n).eval a = true ↔ a = fun _ => true := by
  simp only [allTrueCNF, Std.Sat.CNF.eval, List.all_eq_true, List.forall_mem_ofFn_iff,
    Std.Sat.CNF.Clause.eval_cons, Std.Sat.CNF.Clause.eval_nil, Bool.or_false, beq_iff_eq]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

theorem satRate_allTrue (n : ℕ) : satRate (allTrueCNF n) = 1 / (2 : ℝ) ^ n := by
  classical
  simp [satRate, allTrueCNF_models, Finset.filter_eq']

theorem satRate_contradiction (n : ℕ) : satRate ([[]] : Std.Sat.CNF (Fin n)) = 0 := by
  simp [satRate]

theorem satRate_mem {n : ℕ} (f : Std.Sat.CNF (Fin n)) : satRate f ∈ Set.Icc (0 : ℝ) 1 := by
  unfold satRate
  refine ⟨by positivity, (div_le_one (by positivity)).2 ?_⟩
  have h : (Finset.univ.filter (fun a : Fin n → Bool => f.eval a = true)).card ≤ 2 ^ n := by
    simpa [Fintype.card_fun] using
      Finset.card_le_univ (Finset.univ.filter (fun a : Fin n → Bool => f.eval a = true))
  exact_mod_cast h

theorem satRate_gap {n : ℕ} {f : Std.Sat.CNF (Fin n)} (h : ∃ a, f.eval a = true) :
    1 / (2 : ℝ) ^ n ≤ satRate f := by
  obtain ⟨a, ha⟩ := h
  have hcard : 1 ≤ (Finset.univ.filter (fun a : Fin n → Bool => f.eval a = true)).card :=
    Finset.card_pos.mpr ⟨a, by simp [ha]⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

private theorem satRate_of_unsat {n : ℕ} {f : Std.Sat.CNF (Fin n)} (h : ¬∃ a, f.eval a = true) :
    satRate f = 0 := by
  have hfalse (a : Fin n → Bool) : f.eval a ≠ true := fun ha => h ⟨a, ha⟩
  simp [satRate, hfalse]

/-- Exact precision boundary for deciding *all* n-variable CNFs from a single
adversarially perturbed observation of their satisfying fraction. The common
decoder can randomize. Strictly better than chance is required at every reading. -/
theorem sat_fraction_precision_iff (n : ℕ) (r : ℝ) :
    (∃ readout : ℝ → Probability, ∀ (f : Std.Sat.CNF (Fin n)) (y : ℝ), |satRate f - y| ≤ r →
      ((∃ a, f.eval a = true) → 1 / 2 < (readout y).val) ∧
      ((¬∃ a, f.eval a = true) → (readout y).val < 1 / 2)) ↔ 2 * r < 1 / (2 : ℝ) ^ n := by
  classical
  let gap := 1 / (2 : ℝ) ^ n
  have hgap : 0 ≤ gap := by dsimp [gap]; positivity
  constructor
  · rintro ⟨readout, h⟩
    by_contra hc
    have hsmall : gap ≤ 2 * r := le_of_not_gt hc
    have hno := (h [[]] (gap / 2) (by
      rw [satRate_contradiction, abs_le]
      constructor <;> linarith)).2 (by simp)
    have hyes := (h (allTrueCNF n) (gap / 2) (by
      rw [satRate_allTrue]
      change |gap - gap / 2| ≤ r
      exact abs_le.mpr ⟨by linarith, by linarith⟩)).1
      ⟨fun _ => true, (allTrueCNF_models _).mpr rfl⟩
    exact (lt_asymm hyes hno)
  · intro h
    change 2 * r < gap at h
    let readout (y : ℝ) : Probability :=
      if gap / 2 < y then ⟨1, by simp⟩ else ⟨0, by simp⟩
    refine ⟨readout, ?_⟩
    intro f y hy
    obtain ⟨hlo, hhi⟩ := abs_le.mp hy
    constructor
    · intro hm
      have hs : gap ≤ satRate f := satRate_gap hm
      have ht : gap / 2 < y := by linarith
      norm_num [readout, ht]
    · intro hm
      rw [satRate_of_unsat hm] at hlo
      have ht : ¬gap / 2 < y := by linarith
      norm_num [readout, ht]

/-- A noiseless scalar amplifier with bounded output for inputs in [0,1]. -/
def amplify : ℕ → ℝ → ℝ
  | 0, x => x
  | t + 1, x => min 1 (2 * amplify t x)

theorem amplify_closed_form (t : ℕ) {x : ℝ} (hx : x ≤ 1) :
    amplify t x = min 1 (2 ^ t * x) := by
  induction t with
  | zero => simp [amplify, min_eq_right hx]
  | succ t ih =>
    rw [amplify, ih, pow_succ]
    by_cases hs : 1 ≤ (2 : ℝ) ^ t * x
    · rw [min_eq_left hs, min_eq_left (by norm_num : (1 : ℝ) ≤ 2 * 1),
        min_eq_left (by linarith only [hs])]
    · rw [min_eq_right (le_of_not_ge hs)]
      congr 1
      ring

theorem amplify_mem (t : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    amplify t x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [amplify_closed_form t hx.2]
  exact ⟨le_min zero_le_one (mul_nonneg (by positivity) hx.1), min_le_left _ _⟩

/-- Exact preparation of the satisfying fraction grants a stronger interface.
With that initial coordinate, n noiseless bounded-range updates produce the decision bit. -/
theorem amplify_satRate {n : ℕ} (f : Std.Sat.CNF (Fin n)) :
    amplify n (satRate f) = if ∃ a, f.eval a = true then (1 : ℝ) else 0 := by
  rw [amplify_closed_form n (satRate_mem f).2]
  by_cases h : ∃ a, f.eval a = true
  · rw [if_pos h]
    exact min_eq_left (by simpa [mul_comm] using (div_le_iff₀ (by positivity)).mp (satRate_gap h))
  · simp [h, satRate_of_unsat h]

theorem amplified_readout_correct {n : ℕ} (f : Std.Sat.CNF (Fin n)) (y : ℝ)
    (hy : |amplify n (satRate f) - y| ≤ 1 / 4) :
    1 / 2 < y ↔ ∃ a, f.eval a = true := by
  rw [amplify_satRate, abs_le] at hy
  by_cases h : ∃ a, f.eval a = true <;> simp [h] at hy ⊢ <;> linarith

/-- Exact shot budget criterion for a common bounded-error tester on every
n-variable CNF when each shot reports only a fresh uniform assignment's verdict. -/
theorem sat_shot_budget_iff (n t : ℕ) :
    (∃ test : ShotTest t, ∀ f : Std.Sat.CNF (Fin n),
      ((∃ a, f.eval a = true) → 2 / 3 ≤ test.accept (satRate f)) ∧
      ((¬∃ a, f.eval a = true) → test.accept (satRate f) ≤ 1 / 3)) ↔
    (1 - 1 / (2 : ℝ) ^ n) ^ t ≤ 1 / 2 := by
  constructor
  · rintro ⟨test, h⟩
    have hno := (h [[]]).2 (by simp)
    have hyes := (h (allTrueCNF n)).1 ⟨fun _ => true, (allTrueCNF_models _).mpr rfl⟩
    rw [satRate_contradiction] at hno
    simpa only [satRate_allTrue] using test.miss_probability_bound (satRate_mem _) hno hyes
  · intro hmiss
    let a : Probability := ⟨1 / 3, by norm_num⟩
    refine ⟨ShotTest.acceptOnHit a t, ?_⟩
    intro f
    rw [ShotTest.frontier_attained]
    constructor
    · intro hs
      have hbound := pow_le_pow_left₀ (sub_nonneg.mpr (satRate_mem f).2)
        (sub_le_sub_left (satRate_gap hs) 1) t
      dsimp [a]
      linarith only [hbound, hmiss]
    · intro hu
      simp [satRate_of_unsat hu, a]

/-- Even these two explicit CNFs force exponentially many shots when the
tester only observes whether a fresh uniform assignment satisfies the formula. -/
theorem uniform_sat_readout_lower_bound (n : ℕ) {t : ℕ} (test : ShotTest t)
    (hno : test.accept (satRate ([[]] : Std.Sat.CNF (Fin n))) ≤ 1 / 3)
    (hyes : 2 / 3 ≤ test.accept (satRate (allTrueCNF n))) : 2 ^ n ≤ 2 * t := by
  rw [satRate_contradiction] at hno
  rw [satRate_allTrue] at hyes
  have hsize : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hrate : 1 / (2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one (by positivity)).mpr hsize⟩
  have h := test.shots_times_rate hrate hno hyes
  have hreal : (2 : ℝ) ^ n ≤ 2 * (t : ℝ) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)] at h
    linarith only [h]
  exact_mod_cast hreal

/-- A preparation product lower bound and a separate momentum-spread cap
give a position-spread lower bound. The conclusion is about standard deviation. -/
theorem spread_floor_of_cap {x p c cap : ℝ} (hx : 0 ≤ x) (hcap : 0 < cap)
    (hbudget : p ≤ cap) (hproduct : c ≤ x * p) : c / cap ≤ x :=
  (div_le_iff₀ hcap).mpr (hproduct.trans (mul_le_mul_of_nonneg_left hbudget hx))

/-- At the level of the product inequality alone, every positive first
spread is consistent with equality if the second spread is free to vary. -/
theorem product_allows_any_spread {x c : ℝ} (hx : 0 < x) (hc : 0 < c) :
    ∃ p : ℝ, 0 < p ∧ x * p = c := by
  exact ⟨c / x, div_pos hc hx, by field_simp⟩

/-- A three-point law with masses q/2, 1-q, q/2 at -a, 0, a can have
arbitrarily large variance while the probability of a nonzero error stays q. -/
theorem variance_from_rare_outliers (q : Probability) (hq : 0 < q.val) {v : ℝ} (hv : 0 ≤ v) :
    ∃ a : ℝ, 0 < a ∧ q.val / 2 * (-a) + (1 - q.val) * 0 + q.val / 2 * a = 0 ∧
      v ≤ q.val / 2 * (-a) ^ 2 + (1 - q.val) * 0 ^ 2 + q.val / 2 * a ^ 2 := by
  let a := v / q.val + 1
  have ha : 1 ≤ a := by dsimp [a]; linarith only [div_nonneg hv hq.le]
  have hqa : q.val * a = v + q.val := by dsimp [a]; field_simp
  have hpos : 0 ≤ q.val * a := mul_nonneg hq.le (by linarith)
  refine ⟨a, by linarith, by ring, ?_⟩
  calc
    v ≤ q.val * a := by linarith only [hqa, hq]
    _ ≤ (q.val * a) * a := by simpa using mul_le_mul_of_nonneg_left ha hpos
    _ = _ := by ring

end

end PhysicalPnp.Precision
