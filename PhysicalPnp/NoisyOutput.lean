import PhysicalPnp.DefectPatterns
import PhysicalPnp.GroundCount
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.FieldSimp

/-! Normalized noisy readout for a specified witness and equilibrium success over all witnesses. -/

namespace PhysicalPnp.NoisyOutput

open Verification

def eventMass {A : Type} [Fintype A] (E : A → ℕ) (z : ℚ) (test : A → Bool) : ℚ :=
  ∑ a, if test a then z ^ E a else 0

def probability {A : Type} [Fintype A] (E : A → ℕ) (z : ℚ) (test : A → Bool) : ℚ :=
  eventMass E z test / Gibbs.partition E z

private theorem mass_nonneg {A : Type} [Fintype A] (E : A → ℕ) {z : ℚ} (hz : 0 ≤ z) (test : A → Bool) :
    0 ≤ eventMass E z test := by
  apply Finset.sum_nonneg
  intro a _
  split <;> positivity

private theorem complement_mass {A : Type} [Fintype A] (E : A → ℕ) (z : ℚ) (test : A → Bool) :
    eventMass E z test + eventMass E z (fun a => !(test a)) = Gibbs.partition E z := by
  unfold eventMass Gibbs.partition
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  cases h : test a <;> simp [h]

theorem zero_mass_count {A : Type} [Fintype A] (E : A → ℕ) (z : ℚ) :
    eventMass E z (fun a => decide (E a = 0)) = (Finset.univ.filter fun a => E a = 0).card := by
  unfold eventMass
  calc
    _ = ∑ a, (if E a = 0 then (1 : ℚ) else 0) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases zero : E a = 0 <;> simp [zero]
    _ = _ := Finset.sum_boole _ _

private theorem mass_ge_one {A : Type} [Fintype A] {E : A → ℕ} {z : ℚ} (hz : 0 ≤ z) {test : A → Bool}
    {a : A} (zero : E a = 0) (yes : test a = true) : 1 ≤ eventMass E z test := by
  have single := Finset.single_le_sum (s := Finset.univ)
    (f := fun i => if test i then z ^ E i else 0)
    (fun j _ => by dsimp only; split <;> positivity) (Finset.mem_univ a)
  simpa [eventMass, yes, zero] using single

/-- A unit-weight reference configuration controls the error of every binary observable. -/
private theorem near_reference {A : Type} [Fintype A] (E : A → ℕ) {z : ℚ} (hz : 0 ≤ z)
    (a : A) (zero : E a = 0) (test : A → Bool) :
    |probability E z test - (if test a then 1 else 0)| ≤ 1 - 1 / Gibbs.partition E z := by
  let Z := Gibbs.partition E z
  have pos : 0 < Z := lt_of_lt_of_le zero_lt_one (Gibbs.partition_ge_one_of_zero hz ⟨a, zero⟩)
  have splitMass := complement_mass E z test
  change _ + _ = Z at splitMass
  have nneg := mass_nonneg E hz test
  have cneg := mass_nonneg E hz fun j => !(test j)
  change |eventMass E z test / Z - _| ≤ 1 - 1 / Z
  cases ha : test a with
  | true =>
    have big : 1 ≤ eventMass E z test := mass_ge_one hz zero ha
    have leOne : eventMass E z test / Z ≤ 1 := (div_le_one pos).mpr (by linarith)
    simp only [if_true, abs_of_nonpos (sub_nonpos.mpr leOne)]
    linarith [div_le_div_of_nonneg_right big pos.le]
  | false =>
    have big : 1 ≤ eventMass E z (fun j => !(test j)) := mass_ge_one hz zero (by simp [ha])
    simp only [Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg (div_nonneg nneg pos.le)]
    apply (le_sub_iff_add_le).mpr
    rw [← add_div, div_le_one pos]
    linarith

private theorem bernoulli_loss (K : ℕ) {y : ℚ} (hy : 0 ≤ y) :
    1 - 1 / (1 + y) ^ K ≤ K * (y / (1 + y)) := by
  have pos : 0 < 1 + y := by linarith
  have step : (1 + y)⁻¹ - 1 = -(y / (1 + y)) := by field_simp
  have bound := one_add_mul_sub_le_pow (a := (1 + y)⁻¹) (by linarith [inv_nonneg.mpr pos.le]) K
  rw [step, inv_pow, ← one_div] at bound
  linarith

theorem clean_history_probability {S : Type} [Fintype S] [DecidableEq S] (ref : S)
    (rule : Rule S) {t : ℕ} (row : Window S t) (z : ℚ) :
    probability (defects rule row) z (fun h => decide (defects rule row h = 0)) =
      1 / (1 + (Fintype.card S - 1 : ℕ) * z) ^ ((t+1)^2) := by
  classical
  have clean (h : History S t) : defects rule row h = 0 ↔ h = build rule row :=
    (defects_zero_iff ..).trans (check_iff_build ..)
  have singleton : (Finset.univ.filter fun h => defects rule row h = 0) = {build rule row} := by
    ext h
    simp [clean]
  rw [probability, zero_mass_count, Gibbs.partition, free_output_partition ref]
  simp [singleton]

/-- The unique defect-free history has mass 1/Z. All changes to a readout occur
in the remaining probability, bounded by K times the single-site defect probability. -/
theorem fixed_history_error {S : Type} [Fintype S] [DecidableEq S] (ref : S) (rule : Rule S)
    {t : ℕ} (row : Window S t) (test : History S t → Bool) {z : ℚ} (hz : 0 ≤ z) :
    let y : ℚ := (Fintype.card S - 1 : ℕ) * z
    let K : ℕ := (t + 1) ^ 2
    |probability (defects rule row) z test - (if test (build rule row) then 1 else 0)| ≤
      1 - 1 / (1 + y) ^ K ∧
    1 - 1 / (1 + y) ^ K ≤ K * (y / (1 + y)) := by
  dsimp only
  have zero := (defects_zero_iff rule row _).mpr ((check_iff_build rule row (build rule row)).mpr rfl)
  have h := near_reference (defects rule row) hz _ zero test
  rw [Gibbs.partition, free_output_partition ref] at h
  exact ⟨h, bernoulli_loss _ (by positivity)⟩

def loaded (V : Machine) (x w : Word) (t : ℕ) : Window V.Site t :=
  initialWindow (loadPair V.device x w) 0 t

def acceptsOutput (V : Machine) {t : ℕ} (h : History V.Site t) : Bool :=
  decide (h.finalRow.val.map V.device.read = [true])

def witnessProbability (V : Machine) (x w : Word) (t : ℕ) (z : ℚ) : ℚ :=
  probability (defects V.signalRule (loaded V x w t)) z (acceptsOutput V)

theorem honest_verdict (V : Machine) (x w : Word) (p : ℕ) (b : Bool)
    (halts : (V.run (V.initial x w) p).control = .halt b) :
    acceptsOutput V (build V.signalRule (loaded V x w (p + p + 1))) = b := by
  let t := p + p + 1
  have tip : (build V.signalRule (loaded V x w t)).finalRow.val =
      [evolve V.signalRule (loadPair V.device x w) t 0] :=
    (build_final_contract ..).trans (congrArg Prod.fst (contract_cone ..))
  change decide ((build V.signalRule (loaded V x w t)).finalRow.val.map V.device.read = [true]) = b
  rw [tip, machine_load_pair]
  change decide ([(V.network (V.initial x w) t 0).2] = [true]) = b
  rw [V.origin_output x w p b halts]
  cases b <;> decide

def errorScale (V : Machine) (t : ℕ) : ℕ := (t + 1) ^ 2 * (Fintype.card V.Site - 1)

private theorem loose_bound {S : Type} [Fintype S] [DecidableEq S] (ref : S)
    (rule : Rule S) {t : ℕ} (row : Window S t) (test : History S t → Bool) {z : ℚ} (hz : 0 ≤ z) :
    |probability (defects rule row) z test - (if test (build rule row) then 1 else 0)| ≤
      (((t + 1)^2 * (Fintype.card S - 1) : ℕ) : ℚ) * z := by
  let y : ℚ := (Fintype.card S - 1 : ℕ) * z
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have bound := fixed_history_error ref rule row test hz
  have shrink : y / (1 + y) ≤ y := div_le_self hy (by linarith)
  exact (bound.1.trans bound.2).trans (by
    simpa only [Nat.cast_mul, mul_assoc, y] using
      mul_le_mul_of_nonneg_left shrink (Nat.cast_nonneg ((t + 1) ^ 2) : (0 : ℚ) ≤ _))

theorem witness_probability_error (V : Machine) (x w : Word) (p : ℕ) (b : Bool) {z : ℚ}
    (hz : 0 ≤ z) (halts : (V.run (V.initial x w) p).control = .halt b) :
    |witnessProbability V x w (p + p + 1) z - (if b then 1 else 0)| ≤
      errorScale V (p + p + 1) * z := by
  have h := loose_bound (show V.Site from V.device.load false .blank) V.signalRule
    (loaded V x w (p + p + 1)) (acceptsOutput V) hz
  rwa [honest_verdict V x w p b halts] at h

private def average {A : Type} [Fintype A] (f : A → ℚ) : ℚ := (∑ a, f a) / Fintype.card A

private theorem average_error {A : Type} [Fintype A] [Nonempty A] (f g : A → ℚ) (u : ℚ)
    (h : ∀ a, |f a - g a| ≤ u) : |average f - average g| ≤ u := by
  have pos : 0 < (Fintype.card A : ℚ) := by exact_mod_cast Fintype.card_pos
  simp only [average, ← sub_div, ← Finset.sum_sub_distrib]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ pos).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (abs_le.mp (h a)).1)
  · apply (div_le_iff₀ pos).mpr
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun a _ => (abs_le.mp (h a)).2)

/-- Uniformly choosing a bounded witness approximates the fraction of accepting witnesses. -/
theorem uniform_witness_error (V : Machine) (x : Word) (s p : ℕ) {z : ℚ} (hz : 0 ≤ z)
    (total : Thermal.TotalAt V x s p) :
    let t := p + p + 1
    |(∑ c : Thermal.Certificate s, witnessProbability V x (Thermal.word c) t z) / Fintype.card (Thermal.Certificate s) -
      (∑ c : Thermal.Certificate s, if (V.run (V.initial x (Thermal.word c)) p).control = .halt true
        then 1 else 0) / Fintype.card (Thermal.Certificate s)| ≤ errorScale V t * z := by
  dsimp only
  apply average_error
  intro c
  obtain ⟨b, halts⟩ := total (Thermal.word c) (Thermal.word_bound c)
  have h := witness_probability_error V x (Thermal.word c) p b hz halts
  cases b <;> simpa [halts] using h

private theorem free_excess (K : ℕ) {y : ℚ} (hy : 0 ≤ y) (small : K * y ≤ 1 / 2) :
    (1 + y)^K - 1 ≤ 2 * K * y := by
  let Z := (1 + y)^K
  have pos : 0 < Z := by dsimp [Z]; positivity
  have loss : 1 - 1 / Z ≤ K * y := (bernoulli_loss K hy).trans
    (mul_le_mul_of_nonneg_left (div_le_self hy (by linarith)) (Nat.cast_nonneg K))
  have half : 1 / 2 ≤ 1 / Z := by linarith
  have leTwo : Z ≤ 2 := by linarith [(le_div_iff₀ pos).mp half]
  have excess : (Z - 1) / Z ≤ K * y := by
    rw [sub_div, div_self pos.ne']; exact loss
  have mulBound := mul_le_mul_of_nonneg_left leTwo (mul_nonneg (Nat.cast_nonneg K) hy)
  change Z - 1 ≤ _
  linarith only [(div_le_iff₀ pos).mp excess, mulBound]

private def excitedMass {A : Type} [Fintype A] (E : A → ℕ) (z : ℚ) : ℚ :=
  ∑ a, if E a = 0 then 0 else z ^ E a

private theorem mass_split {A : Type} [Fintype A] (E : A → ℕ) (z : ℚ) :
    eventMass E z (fun a => decide (E a = 0)) + excitedMass E z = Gibbs.partition E z := by
  unfold eventMass excitedMass Gibbs.partition
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases zero : E a = 0 <;> simp [zero]

/-- With the output pin restored, an excited honest history has weight at most z.
All other histories can be charged to the nonconstant terms of the free partition. -/
theorem pinned_excitation_bound {S : Type} [Fintype S] [DecidableEq S]
    (ref : S) (rule : Rule S) {t : ℕ} (row : Window S t) (read : S → Bool) (b : Bool)
    {z : ℚ} (hz : 0 ≤ z) (hle : z ≤ 1) :
    (∑ h : History S t, if energy rule row read b h = 0 then 0 else z ^ energy rule row read b h) ≤
      z + ((1 + (Fintype.card S - 1 : ℕ) * z) ^ ((t + 1)^2) - 1) := by
  classical
  let good := build rule row
  have clean : defects rule row good = 0 := (defects_zero_iff ..).mpr ((check_iff_build ..).mpr rfl)
  calc
    _ ≤ ∑ h : History S t, ((if h = good then z-1 else 0) + z ^ defects rule row h) := by
      apply Finset.sum_le_sum
      intro h _
      by_cases honest : h = good
      · subst h
        rw [if_pos rfl, clean, pow_zero, sub_add_cancel]
        split
        · exact hz
        · rename_i he
          simpa only [pow_one] using pow_le_pow_of_le_one hz hle (Nat.pos_of_ne_zero he)
      · rw [if_neg honest, zero_add]
        split
        · exact pow_nonneg hz _
        · exact pow_le_pow_of_le_one hz hle (Nat.le_add_right ..)
    _ = _ := by
      rw [Finset.sum_add_distrib, free_output_partition ref]
      simp
      ring

/-- Across the genuine bounded certificates and all histories, count the positive-energy
weight without multiplying by the number of arbitrary, high-energy histories. -/
private theorem ensemble_excitation (V : Machine) (x : Word) (s t : ℕ) {z : ℚ}
    (hz : 0 ≤ z) (hle : z ≤ 1) (small : errorScale V t * z ≤ 1 / 2) :
    excitedMass (@Thermal.cost V x s t) z ≤
      Fintype.card (Thermal.Certificate s) * (1 + 2 * (errorScale V t : ℚ)) * z := by
  let W := Thermal.Certificate s
  let D : ℚ := errorScale V t
  let y : ℚ := (Fintype.card V.Site - 1 : ℕ) * z
  let K := (t + 1) ^ 2
  have ky : (K : ℚ) * y = D * z := by simp only [K, y, D, errorScale, Nat.cast_mul, mul_assoc]
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have excess := free_excess K hy (by rw [ky]; exact small)
  have hD : (1 + y)^K - 1 ≤ 2 * (D * z) := by simpa only [mul_assoc, ky] using excess
  calc
    _ = ∑ c : W, ∑ h : History V.Site t,
        if Thermal.cost V x (c,h) = 0 then 0 else z ^ Thermal.cost V x (c,h) :=
      Fintype.sum_prod_type (fun a : Thermal.Configuration V s t =>
        if Thermal.cost V x a = 0 then (0 : ℚ) else z ^ Thermal.cost V x a)
    _ ≤ ∑ _c : W, (1 + 2 * D) * z := by
      apply Finset.sum_le_sum
      intro c _
      have upper := pinned_excitation_bound (show V.Site from V.device.load false .blank) V.signalRule
        (loaded V x (Thermal.word c) t) V.device.read true hz hle
      exact upper.trans (by change z + ((1 + y)^K - 1) ≤ _; linarith only [hD])
    _ = _ := by simp [W, D, mul_assoc]

/-- The exponent of the dyadic witness-and-defect budget. -/
def sampleBits (V : Machine) (s t : ℕ) : ℕ :=
  (s + 1) + ((1 + 2 * errorScale V t).log2 + 1)

private theorem sample_budget (V : Machine) (s t : ℕ) {z : ℚ}
    (cold : z ≤ Thermal.fugacity (sampleBits V s t)) :
    (Fintype.card (Thermal.Certificate s) : ℚ) * (1 + 2 * (errorScale V t : ℚ)) * z ≤ 1 / 4 := by
  let v := 1 + 2 * errorScale V t
  have bits : Fintype.card (Thermal.Certificate s) * v ≤ 2 ^ sampleBits V s t := by
    have W := Thermal.certificate_count s
    rw [sampleBits, pow_add]
    exact Nat.mul_le_mul (by omega) Nat.lt_log2_self.le
  have castBits : (Fintype.card (Thermal.Certificate s) : ℚ) * (1 + 2 * (errorScale V t : ℚ)) ≤
      2 ^ sampleBits V s t := by exact_mod_cast bits
  let F : ℚ := Fintype.card (Thermal.Certificate s) * (1 + 2 * (errorScale V t : ℚ))
  change F * z ≤ _
  have nonneg : 0 ≤ F := by dsimp [F]; positivity
  apply (mul_le_mul_of_nonneg_left cold nonneg).trans
  rw [Thermal.fugacity, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  change F ≤ _ at castBits
  linarith

def groundProbability (V : Machine) (x : Word) (s t : ℕ) (z : ℚ) : ℚ :=
  probability (@Thermal.cost V x s t) z (fun a => decide (Thermal.cost V x a = 0))

private theorem cold_excitation (V : Machine) (x : Word) (s t : ℕ)
    {z : ℚ} (warm : 0 ≤ z) (cold : z ≤ Thermal.fugacity (sampleBits V s t)) :
    excitedMass (@Thermal.cost V x s t) z ≤ 1/4 := by
  let D : ℚ := errorScale V t
  let W : ℚ := Fintype.card (Thermal.Certificate s)
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hW : 1 ≤ W := by
    change (1 : ℚ) ≤ (Fintype.card (Thermal.Certificate s) : ℚ)
    exact_mod_cast (show 1 ≤ Fintype.card (Thermal.Certificate s) from Fintype.card_pos)
  have budget : W * (1 + 2*D) * z ≤ 1/4 := sample_budget V s t cold
  have fge : 1 + 2*D ≤ W*(1 + 2*D) := le_mul_of_one_le_left (by linarith) hW
  have dose := (mul_le_mul_of_nonneg_right fge warm).trans budget
  have small : D*z ≤ 1/2 := by nlinarith [mul_nonneg hD warm]
  have cool : z ≤ 1 := by nlinarith [mul_nonneg hD warm]
  exact (ensemble_excitation V x s t warm cool small).trans budget

/-- A yes input gives a directly checkable zero-energy sample with probability at least
3/4 at a dyadic fugacity with O(s + log(qK)) denominator bits. -/
theorem sample_success (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p)
    {z : ℚ} (warm : 0 < z) (cold : z ≤ Thermal.fugacity (sampleBits V s (p+p+1))) :
    (Thermal.Accepts V x s p → 3 / 4 ≤ groundProbability V x s (p+p+1) z) ∧
    (¬ Thermal.Accepts V x s p → groundProbability V x s (p+p+1) z = 0) := by
  let t := p+p+1
  have bounded := cold_excitation V x s t warm.le cold
  have spec := Thermal.zero_iff_accepts V x s p total
  constructor
  · intro yes
    let E := @Thermal.cost V x s t
    have lower : 1 ≤ Gibbs.partition E z := Gibbs.partition_ge_one_of_zero warm.le (spec.mpr yes)
    change 3/4 ≤ eventMass E z _ / Gibbs.partition E z
    apply (le_div_iff₀ (by linarith : 0 < Gibbs.partition E z)).mpr
    have parts := mass_split E z
    change excitedMass E z ≤ 1/4 at bounded
    linarith
  · intro no
    have none (a : Thermal.Configuration V s t) : Thermal.cost V x a ≠ 0 := fun he => no (spec.mp ⟨a, he⟩)
    simp [groundProbability, probability, eventMass, t, none]

private theorem numerator_le_excited {A : Type} [Fintype A] (E : A → ℕ) {z : ℚ} (hz : 0 ≤ z) :
    (∑ a, (E a : ℚ) * z ^ E a) ≤ excitedMass E (2 * z) := by
  apply Finset.sum_le_sum
  intro a _
  by_cases zero : E a = 0
  · simp [zero]
  · rw [if_neg zero, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hz _)
    exact_mod_cast (Nat.lt_two_pow_self (n := E a)).le

/-- Half the sampling fugacity suffices for the original total mean-energy bands. -/
theorem refined_decision_bands (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p)
    {z : ℚ} (warm : 0 < z) (cold : z ≤ Thermal.fugacity (sampleBits V s (p+p+1) + 1)) :
    (Thermal.Accepts V x s p → Thermal.meanAt V x s (p+p+1) z ≤ 1/4) ∧
    (¬ Thermal.Accepts V x s p → 1 ≤ Thermal.meanAt V x s (p+p+1) z) := by
  let t := p+p+1
  let E := @Thermal.cost V x s t
  have half (n : ℕ) : 2 * Thermal.fugacity (n+1) = Thermal.fugacity n := by
    unfold Thermal.fugacity
    rw [pow_succ]
    field_simp
    ring
  have doubled : 2*z ≤ Thermal.fugacity (sampleBits V s t) := by
    rw [← half]
    exact mul_le_mul_of_nonneg_left cold (by norm_num)
  have small := (numerator_le_excited E warm.le).trans (cold_excitation V x s t (by positivity) doubled)
  have spec := Thermal.zero_iff_accepts V x s p total
  constructor
  · intro yes
    have one : 1 ≤ Gibbs.partition E z := Gibbs.partition_ge_one_of_zero warm.le (spec.mpr yes)
    change (∑ a, (E a : ℚ) * z ^ E a) / Gibbs.partition E z ≤ _
    apply (div_le_iff₀ (by linarith : 0 < Gibbs.partition E z)).mpr
    linarith
  · intro no
    exact Gibbs.mean_ge_one_of_no_zero warm (fun zero => no (spec.mp zero))

/-- Every certificate supplies an honest history costing zero or one. -/
theorem partition_floor (V : Machine) (x : Word) (s t : ℕ) {z : ℚ} (hz : 0 ≤ z) (hle : z ≤ 1) :
    Fintype.card (Thermal.Certificate s) * z ≤ Gibbs.partition (@Thermal.cost V x s t) z := by
  classical
  rw [Gibbs.partition, Fintype.sum_prod_type]
  calc
    _ = ∑ _c : Thermal.Certificate s, z := by simp
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro c _
      let row := loaded V x (Thermal.word c) t
      let good := build V.signalRule row
      have bound : Thermal.cost V x (c, good) ≤ 1 :=
        honest_energy_le_one V.signalRule row V.device.read true
      have wz : z ≤ z ^ Thermal.cost V x (c, good) := by
        simpa only [pow_one] using pow_le_pow_of_le_one hz hle bound
      exact wz.trans (Finset.single_le_sum
        (f := fun h : History V.Site t => z ^ Thermal.cost V x (c,h))
        (fun _ _ => pow_nonneg hz _) (Finset.mem_univ good))

/-- If there is only one accepting configuration, a constant hit probability
requires fugacity of order at most the inverse number of bounded witnesses. -/
theorem ground_probability_upper (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p)
    {z : ℚ} (hz : 0 < z) (hle : z ≤ 1) :
    groundProbability V x s (p+p+1) z ≤ (Fintype.card (Thermal.AcceptingCertificates V x s p) : ℚ) /
      (Fintype.card (Thermal.Certificate s) * z) := by
  let t := p+p+1
  have count : (Finset.univ.filter fun a : Thermal.Configuration V s t => Thermal.cost V x a = 0).card =
      Fintype.card (Thermal.AcceptingCertificates V x s p) :=
    (Fintype.card_subtype _).symm.trans (Thermal.ground_count V x s p total)
  rw [groundProbability, probability, zero_mass_count]
  rw [count]
  have pos : (0 : ℚ) < Fintype.card (Thermal.Certificate s) := by exact_mod_cast Fintype.card_pos
  exact div_le_div_of_nonneg_left (by positivity) (mul_pos pos hz) (partition_floor V x s t hz.le hle)

end PhysicalPnp.NoisyOutput
