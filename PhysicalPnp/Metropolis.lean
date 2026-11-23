import PhysicalPnp.Padding
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A one-spin preparation bottleneck for an explicit satisfiable 2-CNF. -/

namespace PhysicalPnp.Metropolis

open scoped BigOperators
open Std.Sat

noncomputable section

abbrev Spin (m : ℕ) := Fin m → Bool

def aligned (m : ℕ) (b : Bool) : Spin m := fun _ => b

def sites {m : ℕ} (x : Spin m) (b : Bool) : Finset (Fin m) :=
  Finset.univ.filter (fun i => x i = b)

private def implication {m : ℕ} (ij : Fin m × Fin m) : CNF.Clause (Fin m) :=
  [(ij.1, false), (ij.2, true)]

/-- Every ordered pair contributes an implication, and one spin is pinned true. -/
def formula {m : ℕ} (pin : Fin m) : CNF (Fin m) :=
  [(pin, true)] :: (Finset.univ : Finset (Fin m × Fin m)).toList.map implication

theorem clause_count {m : ℕ} (pin : Fin m) : (formula pin).length = m * m + 1 := by
  simp [formula, Fintype.card_prod]

theorem literal_count {m : ℕ} (pin : Fin m) :
    Padding.literalCount (formula pin) = 2 * (m * m) + 1 := by
  simp [Padding.literalCount, formula, implication, Function.comp_def, List.map_map, Fintype.card_prod]
  omega

/-- Each true-to-false ordered pair violates its implication. -/
def energy {m : ℕ} (pin : Fin m) (x : Spin m) : ℕ :=
  (sites x true).card * (sites x false).card + if x pin then 0 else 1

private theorem univ_countP {α : Type*} [Fintype α] [DecidableEq α] (bad : α → Bool) :
    Finset.univ.toList.countP bad = (Finset.univ.filter (fun i => bad i = true)).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((Finset.nodup_toList Finset.univ).filter bad)]
  congr 1
  ext i
  simp

theorem energy_eq_violations {m : ℕ} (pin : Fin m) (x : Spin m) :
    (formula pin).countP (fun c => !(c.eval x)) = energy pin x := by
  have hpairs : (Finset.univ.filter fun ij : Fin m × Fin m =>
      (!(CNF.Clause.eval x (implication ij))) = true) =
      (sites x true).product (sites x false) := by
    ext ⟨i, j⟩
    cases hi : x i <;> cases hj : x j <;> simp [sites, implication, hi, hj]
  unfold formula energy
  rw [List.countP_cons, List.countP_map, univ_countP]
  change (Finset.univ.filter fun ij : Fin m × Fin m =>
    (!(CNF.Clause.eval x (implication ij))) = true).card + _ = _
  rw [hpairs, Finset.product_eq_sprod, Finset.card_product]
  cases h : x pin <;> simp [h]

theorem energy_true {m : ℕ} (pin : Fin m) : energy pin (aligned m true) = 0 := by
  simp [energy, sites, aligned]

theorem energy_false {m : ℕ} (pin : Fin m) : energy pin (aligned m false) = 1 := by
  simp [energy, sites, aligned]

theorem unique_ground {m : ℕ} (pin : Fin m) (x : Spin m) :
    energy pin x = 0 ↔ x = aligned m true := by
  constructor
  · intro hz
    have hp : x pin = true := by
      cases h : x pin <;> simp_all [energy]
    have htrue : 0 < (sites x true).card := Finset.card_pos.mpr ⟨pin, by simp [sites, hp]⟩
    have hempty : sites x false = ∅ := by
      simpa [energy, hp, Nat.ne_of_gt htrue] using hz
    funext i
    cases h : x i with
    | true => rfl
    | false =>
      have hi : i ∈ sites x false := by simp [sites, h]
      simp [hempty] at hi
  · rintro rfl
    exact energy_true _

theorem models_iff {m : ℕ} (pin : Fin m) (x : Spin m) :
    (formula pin).eval x = true ↔ x = aligned m true := by
  rw [← unique_ground pin x, ← energy_eq_violations pin x, List.countP_eq_zero]
  simp [CNF.eval, List.all_eq_true]

private theorem poles_ne {m : ℕ} (pin : Fin m) : aligned m true ≠ aligned m false := by
  intro h
  exact Bool.noConfusion (congrFun h pin)

def flip {m : ℕ} (x : Spin m) (i j : Fin m) : Bool := if j = i then !(x j) else x j

theorem single_flip_energy {m : ℕ} (pin i : Fin m) :
    energy pin (flip (aligned m false) i) = m - 1 + if pin = i then 0 else 1 := by
  let x := flip (aligned m false) i
  have htrue : sites x true = {i} := by
    ext j
    by_cases h : j = i <;> simp [x, sites, flip, aligned, h]
  have hfalse : sites x false = Finset.univ.erase i := by
    ext j
    by_cases h : j = i <;> simp [x, sites, flip, aligned, h]
  change energy pin x = _
  unfold energy
  rw [htrue, hfalse]
  by_cases h : pin = i <;> simp [x, flip, aligned, h]

def partition {m : ℕ} (pin : Fin m) (z : ℝ) : ℝ := ∑ x : Spin m, z ^ energy pin x

def groundMass {m : ℕ} (pin : Fin m) (z : ℝ) : ℝ := 1 / partition pin z

theorem partition_ge_poles {m : ℕ} (pin : Fin m) {z : ℝ} (hz : 0 ≤ z) :
    1 + z ≤ partition pin z := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({aligned m true, aligned m false} : Finset (Spin m)))
    (f := fun x => z ^ energy pin x) (fun _ _ _ => pow_nonneg hz _)
  simpa [partition, poles_ne pin, energy_true, energy_false] using h

theorem cold_enough {m : ℕ} (pin : Fin m) {z : ℝ} (hz : 0 ≤ z)
    (hground : 2 / 3 ≤ groundMass pin z) : z ≤ 1 / 2 := by
  have hZ := partition_ge_poles pin hz
  have hpos : 0 < partition pin z := by linarith
  have h := (le_div_iff₀ hpos).mp hground
  linarith

private theorem mixed_energy {m : ℕ} (pin : Fin m) (x : Spin m)
    (ht : x ≠ aligned m true) (hf : x ≠ aligned m false) : m - 1 ≤ energy pin x := by
  have exists_spin (b : Bool) (h : x ≠ aligned m (!b)) : 0 < (sites x b).card := by
    apply Finset.card_pos.mpr
    by_contra hnone
    apply h
    funext i
    have hi : x i ≠ b := fun e => hnone ⟨i, by simp [sites, e]⟩
    cases b <;> cases hval : x i <;> simp_all [aligned]
  have hpop : (sites x true).card + (sites x false).card = m := by
    simpa [sites] using Finset.filter_card_add_filter_neg_card_eq_card
      (s := Finset.univ) (fun i : Fin m => x i = true)
  have hprod (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : a + b - 1 ≤ a * b := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    obtain ⟨v, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    simp [Nat.succ_mul, Nat.mul_succ]
    omega
  have h := hprod _ _ (exists_spin true hf) (exists_spin false ht)
  unfold energy
  omega

/-- The equilibrium requirement is met at one nonzero, size-independent
temperature for every m ≥ 4. A mixed configuration costs at least m-1. -/
theorem quarter_ground_mass {m : ℕ} (pin : Fin m) (hm : 4 ≤ m) :
    2 / 3 ≤ groundMass pin (1 / 4) := by
  have point (x : Spin m) : (1 / 4 : ℝ) ^ energy pin x ≤
      (if x = aligned m true then 1 else 0) + (if x = aligned m false then 1 / 4 else 0) +
      (1 / 4 : ℝ) ^ (m - 1) := by
    by_cases ht : x = aligned m true
    · subst x
      simp [poles_ne pin, energy_true]
    by_cases hf : x = aligned m false
    · subst x
      simp [ht, energy_false]
    · simpa [ht, hf] using pow_le_pow_of_le_one (by norm_num : 0 ≤ (1 / 4 : ℝ))
        (by norm_num) (mixed_energy pin x ht hf)
  have hZ : partition pin (1 / 4) ≤ 1 + 1 / 4 + (2 : ℝ) ^ m * (1 / 4) ^ (m - 1) := by
    simpa [partition, Finset.sum_add_distrib, Fintype.card_fun] using
      Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset (Spin m))) => point x)
  have htail : (2 : ℝ) ^ m * (1 / 4) ^ (m - 1) ≤ 1 / 4 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have he : 4 + k - 1 = 3 + k := by omega
    calc
      _ = (1 / 4 : ℝ) * (2 * (1 / 4)) ^ k := by rw [he, pow_add, pow_add, mul_pow]; ring
      _ ≤ 1 / 4 := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
  have hpos : 0 < partition pin (1 / 4) := by
    linarith only [partition_ge_poles pin (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  apply (le_div_iff₀ hpos).mpr
  linarith only [hZ, htail]

/-- For a Boltzmann factor 0 ≤ z ≤ 1, every downhill proposal is accepted. -/
def accept {m : ℕ} (pin : Fin m) (z : ℝ) (x y : Spin m) : ℝ :=
  z ^ (energy pin y - energy pin x)

theorem detailed_balance_weight {m : ℕ} (pin : Fin m) (z : ℝ) (x y : Spin m) :
    z ^ energy pin x * accept pin z x y = z ^ energy pin y * accept pin z y x := by
  simp only [accept, ← pow_add]
  congr 1
  omega

theorem accept_mem {m : ℕ} (pin : Fin m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) (x y : Spin m) :
    accept pin z x y ∈ Set.Icc (0 : ℝ) 1 := ⟨pow_nonneg hz.1 _, pow_le_one₀ hz.1 hz.2⟩

theorem single_flip_barrier {m : ℕ} (pin i : Fin m) :
    m - 2 ≤ energy pin (flip (aligned m false) i) - energy pin (aligned m false) := by
  rw [single_flip_energy, energy_false]
  split <;> omega

theorem uphill_accept_bound {m : ℕ} (pin i : Fin m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    accept pin z (aligned m false) (flip (aligned m false) i) ≤ z ^ (m - 2) :=
  pow_le_pow_of_le_one hz.1 hz.2 (single_flip_barrier pin i)

/-- Every nonempty proper block flip out of the false pole creates a mixed state. -/
theorem mixed_proposal_bound {m : ℕ} (pin : Fin m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (y : Spin m) (ht : y ≠ aligned m true) (hf : y ≠ aligned m false) :
    accept pin z (aligned m false) y ≤ z ^ (m - 2) := by
  apply pow_le_pow_of_le_one hz.1 hz.2
  rw [energy_false]
  have h := mixed_energy pin y ht hf
  omega

/-- A finite probability distribution over the next proposed spin. -/
structure Proposal (m : ℕ) where
  weight : Fin m → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

/-- The schedule can depend on the formula, every previously proposed site and
every acceptance/rejection. Each node uses a fresh Metropolis coin after the proposal. -/
inductive Schedule (m : ℕ) : ℕ → Type where
  | done : Schedule m 0
  | step {t : ℕ} (sites : Proposal m) (accepted rejected : Fin m → Schedule m t) : Schedule m (t + 1)

namespace Schedule

/-- Probability of visiting a target by time t, including the starting state. -/
def hit {m : ℕ} (pin : Fin m) (z : ℝ) (target : Spin m → Bool) :
    {t : ℕ} → Schedule m t → Spin m → ℝ
  | _, .done, x => if target x then 1 else 0
  | _, .step law yes no, x =>
    if target x then 1 else ∑ i, law.weight i *
      (accept pin z x (flip x i) * hit pin z target (yes i) (flip x i) +
      (1 - accept pin z x (flip x i)) * hit pin z target (no i) x)

theorem hit_nonneg {m t : ℕ} (pin : Fin m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (target : Spin m → Bool) (plan : Schedule m t) (x : Spin m) : 0 ≤ hit pin z target plan x := by
  induction plan generalizing x with
  | done => cases h : target x <;> simp [hit, h]
  | step law yes no hy hn =>
    simp only [hit]
    split
    · exact zero_le_one
    · apply Finset.sum_nonneg
      intro i _
      have ha := accept_mem pin hz x (flip x i)
      exact mul_nonneg (law.nonneg i) (add_nonneg (mul_nonneg ha.1 (hy i _))
        (mul_nonneg (sub_nonneg.mpr ha.2) (hn i x)))

theorem hit_le_one {m t : ℕ} (pin : Fin m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (target : Spin m → Bool) (plan : Schedule m t) (x : Spin m) : hit pin z target plan x ≤ 1 := by
  induction plan generalizing x with
  | done => cases h : target x <;> simp [hit, h]
  | step law yes no hy hn =>
    simp only [hit]
    split
    · exact le_rfl
    · calc
        _ ≤ ∑ i, law.weight i * 1 := by
          apply Finset.sum_le_sum
          intro i _
          apply mul_le_mul_of_nonneg_left _ (law.nonneg i)
          have ha := accept_mem pin hz x (flip x i)
          linarith only [mul_le_mul_of_nonneg_left (hy i (flip x i)) ha.1,
            mul_le_mul_of_nonneg_left (hn i x) (sub_nonneg.mpr ha.2)]
        _ = 1 := by simp [law.total]

/-- From the all-false state, reaching any target that excludes it requires
an accepted uphill proposal. The scheduling and local computation are unrestricted. -/
theorem hit_from_false {m t : ℕ} (pin : Fin m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (target : Spin m → Bool)
    (hstart : target (aligned m false) = false) (plan : Schedule m t) :
    hit pin z target plan (aligned m false) ≤ (t : ℝ) * z ^ (m - 2) := by
  induction plan with
  | done => simp [hit, hstart]
  | @step t law yes no _ hn =>
    let x := aligned m false
    let bound := z ^ (m - 2)
    have hnonneg : 0 ≤ (t : ℝ) * bound := mul_nonneg t.cast_nonneg (pow_nonneg hz.1 _)
    simp only [hit, hstart, Bool.false_eq_true, ↓reduceIte]
    calc
      _ ≤ ∑ i, law.weight i * (bound + (t : ℝ) * bound) := by
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (law.nonneg i)
        have ha := accept_mem pin hz x (flip x i)
        have hfirst := mul_le_mul_of_nonneg_left (hit_le_one pin hz target (yes i) (flip x i)) ha.1
        have hstay := mul_le_mul_of_nonneg_left (hn i) (sub_nonneg.mpr ha.2)
        have hsecond : (1 - accept pin z x (flip x i)) * ((t : ℝ) * bound) ≤ (t : ℝ) * bound :=
          mul_le_of_le_one_left hnonneg (by linarith only [ha.1])
        exact add_le_add ((hfirst.trans_eq (mul_one _)).trans (uphill_accept_bound pin i hz))
          (hstay.trans hsecond)
      _ = _ := by rw [← Finset.sum_mul, law.total]; push_cast; dsimp [bound]; ring

end Schedule

theorem witness_hit_at_temperature {m t : ℕ} (pin : Fin m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (plan : Schedule m t) : Schedule.hit pin z (fun x => (formula pin).eval x) plan (aligned m false) ≤
      (t : ℝ) * z ^ (m - 2) := by
  have hfalse : (formula pin).eval (aligned m false) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => (poles_ne pin).symm ((models_iff pin _).mp h)
  exact Schedule.hit_from_false pin hz _ hfalse plan

theorem witness_hit_bound {m t : ℕ} (pin : Fin m) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1)
    (hground : 2 / 3 ≤ groundMass pin z) (plan : Schedule m t) :
    Schedule.hit pin z (fun x => (formula pin).eval x) plan (aligned m false) ≤
      (t : ℝ) / (2 : ℝ) ^ (m - 2) := by
  have h := (witness_hit_at_temperature pin hz plan).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hz.1 (cold_enough pin hz.1 hground) (m - 2)) t.cast_nonneg)
  simpa only [div_pow, one_pow, mul_one_div] using h

theorem fixed_temperature_steps {m t : ℕ} (pin : Fin m) (plan : Schedule m t)
    (hprepared : 2 / 3 ≤ Schedule.hit pin (1 / 4) (fun x => (formula pin).eval x) plan (aligned m false)) :
    2 * 4 ^ (m - 2) ≤ 3 * t := by
  have h := hprepared.trans (witness_hit_at_temperature pin (by norm_num) plan)
  rw [div_pow, one_pow, mul_one_div] at h
  rw [le_div_iff₀ (by positivity)] at h
  exact_mod_cast (show (2 : ℝ) * 4 ^ (m - 2) ≤ 3 * (t : ℝ) by linarith only [h])

example {t : ℕ} (pin : Fin 16) (plan : Schedule 16 t)
    (success : 2 / 3 ≤ Schedule.hit pin (1 / 4) (fun x => (formula pin).eval x) plan (aligned 16 false)) :
    178956971 ≤ t := by
  have h := fixed_temperature_steps pin plan success
  norm_num at h
  omega

/-- The collective sign flip sends this start directly to the unique witness
and the Metropolis rule accepts the downhill proposal with probability one. -/
theorem collective_bypass {m : ℕ} (pin : Fin m) (z : ℝ) :
    (fun i => !(aligned m false i)) = aligned m true ∧
    accept pin z (aligned m false) (aligned m true) = 1 ∧
    (formula pin).eval (aligned m true) = true := by
  exact ⟨rfl, by simp [accept, energy_true, energy_false], (models_iff _ _).mpr rfl⟩

end

end PhysicalPnp.Metropolis
