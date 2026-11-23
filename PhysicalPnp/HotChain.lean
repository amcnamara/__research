import PhysicalPnp.HotReadout
import PhysicalPnp.WarmMeasurement
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div

/-! Binary open Ising chain with fixed endpoints. A uniform configuration
proposal reports one bit, with conditional success probability z^energy. -/

namespace PhysicalPnp.HotChain

abbrev Spins (n : ℕ) := Fin n → Bool

def mismatch (a b : Bool) : ℕ := if a=b then 0 else 1

/-- Energy counts locally disagreeing neighboring spins, including the bonds
joining the n internal spins to their two fixed endpoints. -/
def energy : (n : ℕ) → Bool → Bool → Spins n → ℕ
  | 0, left, right, _ => mismatch left right
  | n+1, left, right, x => mismatch left (x 0) + energy n (x 0) right (Fin.tail x)

theorem energy_le (n : ℕ) (left right : Bool) (x : Spins n) : energy n left right x ≤ n+1 := by
  induction n generalizing left with
  | zero => cases left <;> cases right <;> simp [energy, mismatch]
  | succ n ih =>
    have h := ih (x 0) (Fin.tail x)
    have edge : mismatch left (x 0) ≤ 1 := by unfold mismatch; split <;> decide
    rw [energy]
    omega

theorem energy_zero (n : ℕ) (l r : Bool) (x : Spins n) :
    energy n l r x = 0 ↔ l=r ∧ ∀ i, x i=r := by
  induction n generalizing l with
  | zero => by_cases h : l=r <;> simp [energy, mismatch, h]
  | succ n ih =>
    simp only [energy, Nat.add_eq_zero_iff, ih, Fin.forall_fin_succ, Fin.tail]
    have step : mismatch l (x 0) = 0 ↔ l=x 0 := by by_cases h : l=x 0 <;> simp [mismatch,h]
    rw [step]
    constructor
    · rintro ⟨eq, top, tail⟩
      exact ⟨eq.trans top, top, tail⟩
    · rintro ⟨eq, top, tail⟩
      exact ⟨eq.trans top.symm, top, tail⟩

theorem equal_ground (n : ℕ) : ∃! x : Spins n, energy n false false x = 0 := by
  refine ⟨fun _ => false, (energy_zero ..).mpr ⟨rfl, fun _ => rfl⟩, ?_⟩
  intro x h
  exact funext ((energy_zero ..).mp h).2

theorem opposite_no_ground (n : ℕ) (x : Spins n) : energy n true false x ≠ 0 :=
  fun h => Bool.noConfusion ((energy_zero ..).mp h).1

def partition {R : Type*} [CommRing R] (n : ℕ) (l r : Bool) (z : R) : R :=
  ∑ x : Spins n, z ^ energy n l r x

theorem step {R : Type*} [CommRing R] (n : ℕ) (l r : Bool) (z : R) :
    partition (n+1) l r z = z^mismatch l false * partition n false r z +
      z^mismatch l true * partition n true r z := by
  unfold partition
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp (fun x => z^energy (n+1) l r x),
    Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fin.consEquiv_apply, energy, Fin.cons_zero, Fin.tail_cons, pow_add, ← Finset.mul_sum]
  exact add_comm _ _

/-- The antisymmetric eigenvalue of the two-by-two transfer matrix is 1−z. -/
theorem gap {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    partition n false false z - partition n true false z = (1-z)^(n+1) := by
  induction n with
  | zero => simp [partition, energy, mismatch]
  | succ n ih =>
    rw [step, step, pow_succ]
    simp only [mismatch, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false, pow_zero,
      pow_one, one_mul]
    rw [← ih]
    ring

theorem total {R : Type*} [CommRing R] (n : ℕ) (z : R) :
    partition n false false z + partition n true false z = (1+z)^(n+1) := by
  induction n with
  | zero => simp [partition, energy, mismatch]
  | succ n ih =>
    rw [step, step, pow_succ]
    simp only [mismatch, if_true, Bool.true_eq_false, Bool.false_eq_true, if_false, pow_zero,
      pow_one, one_mul]
    rw [← ih]
    ring

/-- All the coefficients of the expansion about infinite temperature, in the
coordinate u = 1−z, agree except for a unit at degree n+1. -/
theorem centered_coefficient (n k : ℕ) :
    (partition n false false (1-(Polynomial.X : Polynomial ℚ))).coeff k -
    (partition n true false (1-(Polynomial.X : Polynomial ℚ))).coeff k =
      if k=n+1 then 1 else 0 := by
  rw [← Polynomial.coeff_sub, gap, sub_sub_cancel, Polynomial.coeff_X_pow]

open Polynomial in
theorem derivatives_at_one (n k : ℕ) (hk : k≤n) :
    ((derivative^[k]) (partition n false false (X : Polynomial ℚ))).eval 1 =
      ((derivative^[k]) (partition n true false (X : Polynomial ℚ))).eval 1 := by
  have hd : (X-C (1:ℚ))^(n+1) ∣ partition n false false X - partition n true false X := by
    rw [gap]
    refine ⟨(-1)^(n+1), ?_⟩
    rw [← mul_pow, map_one]
    ring
  have hd' := (dvd_pow_self (X-C (1:ℚ)) (Nat.sub_ne_zero_of_lt (show k<n+1 by omega))).trans
    (pow_sub_dvd_iterate_derivative_of_pow_dvd k hd)
  simpa only [IsRoot, iterate_derivative_sub, eval_sub, sub_eq_zero] using dvd_iff_isRoot.mp hd'

theorem unit_numerator_gap (n q : ℕ) (hq : 0<q) :
    HotReadout.numerator (energy n false false) (n+1) q =
      HotReadout.numerator (energy n true false) (n+1) q + 1 := by
  have hn : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := gap n (HotReadout.fugacity q)
  change Gibbs.partition _ _ - Gibbs.partition _ _ = _ at h
  have scale : (1-HotReadout.fugacity q)^(n+1) * (q:ℚ)^(n+1) = 1 := by
    rw [← mul_pow, HotReadout.fugacity_eq hq]
    field_simp
  have diff : (HotReadout.numerator (energy n false false) (n+1) q : ℚ) -
      HotReadout.numerator (energy n true false) (n+1) q = 1 := by
    rw [HotReadout.numerator_eq _ (energy_le n false false) hq,
      HotReadout.numerator_eq _ (energy_le n true false) hq,
      ← sub_mul, h, scale]
  exact_mod_cast sub_eq_iff_eq_add.mp diff |>.trans (add_comm _ _)

/-- Exact symbolic evaluation from the raw chain length and radix. -/
theorem raw_numerators (n q : ℕ) (hq : 0<q) :
    (HotReadout.numerator (energy n false false) (n+1) q,
     HotReadout.numerator (energy n true false) (n+1) q) =
    (((2*q-1)^(n+1)+1)/2, (2*q-1)^(n+1)/2) := by
  have hn : (q:ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have h := total n (HotReadout.fugacity q)
  change Gibbs.partition _ _ + Gibbs.partition _ _ = _ at h
  have factor : (1+HotReadout.fugacity q)*(q:ℚ) = (2*q-1 : ℕ) := by
    rw [HotReadout.fugacity_eq hq, Nat.cast_sub (by omega : 1≤2*q)]
    push_cast
    field_simp
    ring
  have hs : (HotReadout.numerator (energy n false false) (n+1) q : ℚ) +
      HotReadout.numerator (energy n true false) (n+1) q = ((2*q-1 : ℕ):ℚ)^(n+1) := by
    rw [HotReadout.numerator_eq _ (energy_le n false false) hq,
      HotReadout.numerator_eq _ (energy_le n true false) hq, ← add_mul, h, ← mul_pow, factor]
  have sumNat : HotReadout.numerator (energy n false false) (n+1) q +
      HotReadout.numerator (energy n true false) (n+1) q = (2*q-1)^(n+1) := by exact_mod_cast hs
  have unit := unit_numerator_gap n q hq
  apply Prod.ext <;> dsimp <;> omega

/-- Per-shot success probability for a uniform spin proposal followed by a
coin of conditional probability z^E. The left endpoint is the hidden pin. -/
def bias {R : Type*} [Field R] (n : ℕ) (pin : Bool) (z : R) : R :=
  partition n pin false z / 2^n

theorem bias_gap {R : Type*} [Field R] (n : ℕ) (z : R) :
    bias n false z - bias n true z = (1-z)^(n+1) / 2^n := by
  rw [bias,bias,← sub_div, gap]

theorem hot_bias_gap (n q : ℕ) (hq : 0<q) :
    bias n false (HotReadout.fugacity q) - bias n true (HotReadout.fugacity q) =
      1 / ((2:ℚ)^n * (q:ℚ)^(n+1)) := by
  rw [bias_gap, HotReadout.fugacity_eq hq, sub_sub_cancel, div_pow, one_pow, div_div, mul_comm]

theorem bias_ticket_ratio (n q : ℕ) (hq : 0<q) (pin : Bool) :
    bias n pin (HotReadout.fugacity q) = (HotReadout.numerator (energy n pin false) (n+1) q : ℚ) /
      ((2:ℚ)^n * (q:ℚ)^(n+1)) := by
  rw [HotReadout.numerator_eq _ (energy_le n pin false) hq]
  have ne : (q:ℚ)^(n+1) ≠ 0 := by exact_mod_cast (pow_pos hq _).ne'
  change _ / _ = _ * _ / (_ * _)
  rw [mul_div_mul_right _ _ ne]
  rfl

theorem bias_mem (n : ℕ) (pin : Bool) {z : ℝ} (hz : z ∈ Set.Icc (0:ℝ) 1) :
    bias n pin z ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => pow_nonneg hz.1 _) (by positivity)
  · apply (div_le_one (by positivity : (0:ℝ) < 2^n)).mpr
    exact (Finset.sum_le_sum (s := (Finset.univ : Finset (Spins n)))
      fun x _ => pow_le_one₀ hz.1 hz.2 (n := energy n pin false x)).trans_eq
      (by simp [Spins, Fintype.card_fun])

theorem shot_budget (n q : ℕ) (hq : 0<q) {t : ℕ} (test : Precision.ShotTest t)
    (yes : 2/3 ≤ test.accept (bias n false (HotReadout.fugacity q : ℝ)))
    (no : test.accept (bias n true (HotReadout.fugacity q : ℝ)) ≤ 1/3) :
    2^n * q^(n+1) ≤ 3*t := by
  have z1 := HotReadout.fugacity_mem hq
  have z2 : (HotReadout.fugacity q : ℝ) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨by exact_mod_cast z1.1, by exact_mod_cast z1.2⟩
  have hqn : (0:ℝ) < q := by exact_mod_cast hq
  have diff : bias n false (HotReadout.fugacity q : ℝ) - bias n true (HotReadout.fugacity q : ℝ) =
      1 / ((2:ℝ)^n * (q:ℝ)^(n+1)) := by
    rw [bias_gap, HotReadout.fugacity_eq hq]
    push_cast
    rw [sub_sub_cancel, div_pow, one_pow, div_div, mul_comm]
  have ord := sub_nonneg.mp (show 0 ≤ bias n false (HotReadout.fugacity q : ℝ) -
    bias n true (HotReadout.fugacity q : ℝ) by rw [diff]; positivity)
  have bound := (le_abs_self _).trans (WarmMeasurement.shot_gap (bias_mem n false z2)
    (bias_mem n true z2) ord test)
  rw [diff] at bound
  have need : (1:ℝ)/3 ≤ (t:ℝ) / ((2:ℝ)^n * (q:ℝ)^(n+1)) := by
    rw [mul_one_div] at bound
    linarith only [yes, no, bound]
  rw [le_div_iff₀ (by positivity)] at need
  have out : (2:ℝ)^n * (q:ℝ)^(n+1) ≤ 3*t := by linarith only [need]
  exact_mod_cast out

/-- Every internal node can choose a new fugacity based on all earlier flags.
Its distance from the infinite-temperature point is at most ε. -/
inductive Protocol (ε : ℝ) : ℕ → Type
  | leaf (yes : Precision.Probability) : Protocol ε 0
  | shot {t : ℕ} (z : Set.Icc (0:ℝ) 1) (hot : 1-z.val ≤ ε)
      (miss hit : Protocol ε t) : Protocol ε (t+1)

noncomputable def Protocol.accept {ε : ℝ} (n : ℕ) (pin : Bool) : {t : ℕ} → Protocol ε t → ℝ
  | _, .leaf a => a.val
  | _, .shot z _ miss hit => (1-bias n pin z.val)*miss.accept n pin + bias n pin z.val*hit.accept n pin

theorem Protocol.accept_mem {ε : ℝ} (n : ℕ) (pin : Bool) {t : ℕ} (p : Protocol ε t) :
    p.accept n pin ∈ Set.Icc (0:ℝ) 1 := by
  induction p with
  | leaf yes => exact yes.property
  | shot z _ miss hit hm hh =>
    have b := bias_mem n pin z.property
    constructor
    · exact add_nonneg (mul_nonneg (sub_nonneg.mpr b.2) hm.1) (mul_nonneg b.1 hh.1)
    · change (1-_)*_ + _*_ ≤ 1
      calc
        _ ≤ (1-bias n pin z.val)*1 + bias n pin z.val*1 :=
          add_le_add (mul_le_mul_of_nonneg_left hm.2 (sub_nonneg.mpr b.2))
            (mul_le_mul_of_nonneg_left hh.2 b.1)
        _ = 1 := by ring

theorem adaptive_gap (n : ℕ) {ε : ℝ} {t : ℕ} (test : Protocol ε t) :
    |test.accept n false - test.accept n true| ≤ t * (ε^(n+1)/(2:ℝ)^n) := by
  induction test with
  | leaf _ => simp [Protocol.accept]
  | @shot t z hot miss hit hm hh =>
    let p := bias n false z.val
    let q := bias n true z.val
    let δ := ε^(n+1)/(2:ℝ)^n
    have p0 := (bias_mem n false z.property).1
    have p1 := (bias_mem n false z.property).2
    have pnon : 0 ≤ p := p0
    have pmiss : 0 ≤ 1-p := sub_nonneg.mpr p1
    have d0 : 0 ≤ p-q := by
      rw [show p-q = _ by exact bias_gap n z.val]
      exact div_nonneg (pow_nonneg (sub_nonneg.mpr z.property.2) _) (by positivity)
    have d1 : p-q ≤ δ := by
      rw [show p-q = _ by exact bias_gap n z.val]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr z.property.2) hot _) (by positivity)
    have cross : |hit.accept n true - miss.accept n true| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith only [(hit.accept_mem n true).1, (hit.accept_mem n true).2,
        (miss.accept_mem n true).1, (miss.accept_mem n true).2]
    calc
      _ = |(1-p)*(miss.accept n false - miss.accept n true) +
              p*(hit.accept n false - hit.accept n true) + (p-q)*(hit.accept n true - miss.accept n true)| := by
        change |((1-p)*_+p*_)-((1-q)*_+q*_)| = _
        congr 1
        ring
      _ ≤ |(1-p)*(miss.accept n false - miss.accept n true)| + |p*(hit.accept n false - hit.accept n true)|
            + |(p-q)*(hit.accept n true - miss.accept n true)| :=
        (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
      _ ≤ (1-p)*(t*δ) + p*(t*δ) + (p-q)*1 := by
        simp only [abs_mul, abs_of_nonneg pmiss, abs_of_nonneg pnon, abs_of_nonneg d0]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm pmiss) (mul_le_mul_of_nonneg_left hh pnon))
          (mul_le_mul_of_nonneg_left cross d0)
      _ ≤ (1-p)*(t*δ) + p*(t*δ) + δ := by simpa only [mul_one] using add_le_add_left d1 _
      _ = _ := by change _ = (↑(t+1):ℝ)*δ; push_cast; ring

/-- Even if every temperature is selected from the full interval [1−1/q,1]
after previous outcomes, the same necessary number of flags applies. q=1
allows the entire physical fugacity interval [0,1]. -/
theorem adaptive_shot_budget (n q : ℕ) (hq : 0<q) {t : ℕ} (test : Protocol (1/(q:ℝ)) t)
    (yes : 2/3 ≤ test.accept n false) (no : test.accept n true ≤ 1/3) :
    2^n * q^(n+1) ≤ 3*t := by
  have hqn : (0:ℝ) < q := by exact_mod_cast hq
  have bound := (le_abs_self _).trans (adaptive_gap n test)
  rw [div_pow, one_pow, div_div, mul_comm ((q:ℝ)^(n+1)), mul_one_div] at bound
  have need : (1:ℝ)/3 ≤ (t:ℝ) / ((2:ℝ)^n * (q:ℝ)^(n+1)) := by linarith only [yes, no, bound]
  rw [le_div_iff₀ (by positivity)] at need
  have out : (2:ℝ)^n * (q:ℝ)^(n+1) ≤ 3*t := by linarith only [need]
  exact_mod_cast out

end PhysicalPnp.HotChain
