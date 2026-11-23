import PhysicalPnp.Gibbs
import PhysicalPnp.GroundEnergy
import PhysicalPnp.HistoryCount
import Mathlib.Algebra.BigOperators.Fin

/-! Finite-temperature prediction on a raw input, with every bounded witness
and every causal history present. No satisfying witness or energy minimum is
supplied to the predictor. -/

namespace PhysicalPnp.Thermal

open Verification

/-- Each possible certificate occurs once, including the empty certificate. -/
abbrev Certificate (s : ℕ) := Σ k : Fin (s + 1), Fin k.val → Bool

def word {s : ℕ} (c : Certificate s) : Word := List.ofFn c.2

def encodeWord {s : ℕ} (w : Word) (hw : w.length ≤ s) : Certificate s :=
  ⟨⟨w.length, Nat.lt_succ_of_le hw⟩, w.get⟩

@[simp] theorem word_encode {s : ℕ} (w : Word) (hw : w.length ≤ s) :
    word (encodeWord w hw) = w := List.ofFn_get w

theorem word_bound {s : ℕ} (c : Certificate s) : (word c).length ≤ s := by
  simpa [word] using Nat.le_of_lt_succ c.1.isLt

theorem certificate_count (s : ℕ) : Fintype.card (Certificate s) + 1 = 2 ^ (s + 1) := by
  simp only [Certificate, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [pow_succ 2 (s + 1)]
    omega

abbrev Configuration (V : Machine) (s t : ℕ) := Certificate s × History V.Site t

private instance configNonempty (V : Machine) (s t : ℕ) : Nonempty (Configuration V s t) :=
  ⟨encodeWord [] (Nat.zero_le _),
   build V.signalRule (initialWindow (loadPair V.device [] []) 0 t)⟩

def cost (V : Machine) (x : Word) {s t : ℕ} (a : Configuration V s t) : ℕ :=
  energy V.signalRule (initialWindow (loadPair V.device x (word a.1)) 0 t) V.device.read true a.2

/-- A crude uniform upper bound on the number of bits needed to index the whole ensemble. -/
def indexBits (V : Machine) (s t : ℕ) : ℕ := s + 1 + Fintype.card V.Site * (t + 1) ^ 2

theorem config_count_bound (V : Machine) (s t : ℕ) :
    Fintype.card (Configuration V s t) ≤ 2 ^ indexBits V s t := by
  have hc := certificate_count s
  have hq : Fintype.card V.Site ≤ 2 ^ Fintype.card V.Site := Nat.lt_two_pow_self.le
  rw [show Fintype.card (Configuration V s t) =
    Fintype.card (Certificate s) * Fintype.card (History V.Site t) by
      exact Fintype.card_prod .., history_card, indexBits, pow_add, pow_mul]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hq _)

/-- A finite positive Boltzmann factor. Inverse temperature in unit-penalty
units is (bits+2) times ln 2. -/
def fugacity (bits : ℕ) : ℚ := 1 / ((2 : ℚ) ^ bits * 4)

theorem cold_budget (V : Machine) (s t : ℕ) :
    (Fintype.card (Configuration V s t) : ℚ) * fugacity (indexBits V s t) ≤ 1 / 4 := by
  have bound : (Fintype.card (Configuration V s t) : ℚ) ≤ (2 : ℚ) ^ indexBits V s t := by
    exact_mod_cast config_count_bound V s t
  rw [fugacity, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem polynomial_index_bits (V : Machine) (s clock : Polynomial ℕ) (n : ℕ) :
    indexBits V (s.eval n) (clock.eval n) =
      (s + 1 + Polynomial.C (Fintype.card V.Site) * (clock + 1)^2).eval n := by
  simp [indexBits, Polynomial.eval_pow]

theorem fugacity_denominator_bits (bits : ℕ) :
    Nat.log2 (2 ^ bits * 4) + 1 = bits + 3 := by
  rw [show 2 ^ bits * 4 = 2 ^ (bits + 2) by rw [pow_add]; rfl, Nat.log2_two_pow]

def meanAt (V : Machine) (x : Word) (s t : ℕ) (z : ℚ) : ℚ :=
  Gibbs.meanEnergy (@cost V x s t) z

def Accepts (V : Machine) (x : Word) (s p : ℕ) : Prop :=
  ∃ w : Word, w.length ≤ s ∧ (V.run (V.initial x w) p).control = .halt true

def TotalAt (V : Machine) (x : Word) (s p : ℕ) : Prop :=
  ∀ w : Word, w.length ≤ s → ∃ b, (V.run (V.initial x w) p).control = .halt b

theorem zero_iff_accepts (V : Machine) (x : Word) (s p : ℕ) (total : TotalAt V x s p) :
    (∃ a : Configuration V s (p + p + 1), cost V x a = 0) ↔ Accepts V x s p := by
  constructor
  · rintro ⟨⟨c, hist⟩, hc⟩
    obtain ⟨b, halts⟩ := total (word c) (word_bound c)
    have obs : Observed V x (word c) (p + p + 1) true := ⟨hist, (energy_zero_iff ..).mp hc⟩
    have yes := (observed_halt_iff V x _ p b true halts).mp obs
    exact ⟨word c, word_bound c, yes ▸ halts⟩
  · rintro ⟨w, hw, halts⟩
    obtain ⟨hist, valid, out⟩ := (observed_halt_iff V x w p true true halts).mpr rfl
    refine ⟨⟨encodeWord w hw, hist⟩, ?_⟩
    simp only [cost, word_encode, energy_zero_iff]
    exact ⟨valid, out⟩

theorem decision_bands (V : Machine) (x : Word) (s p : ℕ) (total : TotalAt V x s p) {z : ℚ}
    (warm : 0 < z) (cold : z ≤ fugacity (indexBits V s (p + p + 1))) :
    (Accepts V x s p → meanAt V x s (p + p + 1) z ≤ 1 / 4) ∧
    (¬ Accepts V x s p → 1 ≤ meanAt V x s (p + p + 1) z) := by
  let t := p + p + 1
  have small : z ≤ 1 / 2 := by
    have h : (1 : ℚ) ≤ 2 ^ indexBits V s t := one_le_pow₀ (by norm_num)
    apply cold.trans
    unfold fugacity
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    linarith
  have gap := zero_iff_accepts V x s p total
  constructor
  · intro yes
    apply (Gibbs.mean_le_of_zero warm small (gap.mpr yes)).trans
    exact (mul_le_mul_of_nonneg_left cold (Nat.cast_nonneg _)).trans (cold_budget V s t)
  · intro no
    exact Gibbs.mean_ge_one_of_no_zero warm (fun zero => no (gap.mp zero))

/-- In violations per constraint the required additive accuracy is 1/(8C).
Multiplying by C restores the total-energy units used in the decision gap. -/
theorem read_thermal_mean (V : Machine) (x : Word) (s p : ℕ) (total : TotalAt V x s p)
    {z y : ℚ} (hz : 0 < z) (cold : z ≤ fugacity (indexBits V s (p + p + 1)))
    (reading : |(terms (p+p+1) : ℚ) * y - meanAt V x s (p+p+1) z| ≤ 1 / 8) :
    (terms (p+p+1) : ℚ) * y < 1 / 2 ↔ Accepts V x s p := by
  obtain ⟨hl, hu⟩ := abs_le.mp reading
  obtain ⟨yes, no⟩ := decision_bands V x s p total hz cold
  exact ⟨fun h => by by_contra wrong; linarith only [no wrong, hl, h],
    fun h => by linarith only [yes h, hu]⟩

/-- This is a raw-input language. Computing the rational sum by enumerating
the configurations is permitted by the definition and can take exponential time. -/
def prediction (V : Machine) (s p : Polynomial ℕ) : Language := fun x =>
  let t := p.eval x.length + p.eval x.length + 1
  decide (meanAt V x (s.eval x.length) t (fugacity (indexBits V (s.eval x.length) t)) < 1 / 2)

theorem prediction_iff (V : Machine) (s p : Polynomial ℕ) (x : Word)
    (total : TotalAt V x (s.eval x.length) (p.eval x.length)) :
    prediction V s p x = true ↔ Accepts V x (s.eval x.length) (p.eval x.length) := by
  have bands := decision_bands V x _ _ total (by unfold fugacity; positivity) le_rfl
  simp only [prediction, decide_eq_true_eq]
  constructor
  · intro h
    by_contra no
    linarith only [h, bands.2 no]
  · intro yes
    linarith only [bands.1 yes]

/-- Efficient deterministic threshold prediction on this family is equivalent to P = NP.
The device and both bounds are fixed before the input is supplied. -/
theorem p_equals_np_iff_thermal_prediction :
    PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
      (∀ x : Word, TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (prediction V s p) := by
  constructor
  · intro eq V s p total
    apply (eq _).mpr
    exact ⟨V, s, p, total, fun x => prediction_iff V s p x (total x)⟩
  · intro solve L
    refine ⟨p_subset_np, fun hl => ?_⟩
    obtain ⟨V, s, p, total, spec⟩ := hl
    have same : prediction V s p = L := funext fun x =>
      Bool.eq_iff_iff.mpr ((prediction_iff V s p x (total x)).trans (spec x).symm)
    exact same ▸ solve V s p total

end PhysicalPnp.Thermal
