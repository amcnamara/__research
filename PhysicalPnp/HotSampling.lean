import PhysicalPnp.HotReadout
import Mathlib.Algebra.BigOperators.Fin

/-! Sampling the high-temperature verifier ensemble by exact rejection from fair bits. -/

namespace PhysicalPnp.HotSampling

open HotReadout

variable {A : Type*} [Fintype A] [Nonempty A]

def uniform {S : Type*} [Fintype S] (g : S → ℚ) : ℚ := (∑ x, g x) / Fintype.card S

def rate (E : A → ℕ) (q : ℕ) := uniform (fun x => fugacity q ^ E x)

def thermal (E : A → ℕ) (q : ℕ) (g : A → ℚ) : ℚ :=
  (∑ x, fugacity q ^ E x * g x) / Gibbs.partition E (fugacity q)

theorem uniform_const {S : Type*} [Fintype S] [Nonempty S] (v : ℚ) :
    uniform (fun _ : S => v) = v := by
  have ne : (Fintype.card S : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [uniform, ne]

theorem uniform_mono {f g : A → ℚ} (h : ∀ x, f x ≤ g x) : uniform f ≤ uniform g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => h a) (by positivity)

private theorem bernoulli (z : ℚ) (hz : z ∈ Set.Icc (0:ℚ) 1) (e : ℕ) :
    1 - (e:ℚ)*(1-z) ≤ z^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have bound := pow_le_one₀ hz.1 hz.2 (n := e)
    have extra := mul_nonneg (sub_nonneg.mpr bound) (sub_nonneg.mpr hz.2)
    rw [pow_succ, Nat.cast_succ]
    linarith only [ih, extra]

theorem rate_mem (E : A → ℕ) {q : ℕ} (hq : 0<q) : rate E q ∈ Set.Icc (0:ℚ) 1 := by
  have hz := fugacity_mem hq
  constructor
  · rw [← uniform_const (S := A) 0]
    exact uniform_mono fun a => pow_nonneg hz.1 (E a)
  · rw [← uniform_const (S := A) 1]
    exact uniform_mono fun a => pow_le_one₀ hz.1 hz.2

theorem miss_le (E : A → ℕ) {C q : ℕ} (bounded : ∀ a, E a ≤ C) (hq : 0<q) :
    1-rate E q ≤ (C:ℚ)/q := by
  have low (x : A) : 1-(C:ℚ)/q ≤ fugacity q ^ E x := by
    have h := bernoulli (fugacity q) (fugacity_mem hq) (E x)
    rw [fugacity_eq hq, sub_sub_cancel, ← div_eq_mul_one_div] at h
    rw [← fugacity_eq hq] at h
    have en : (E x : ℚ) ≤ (C : ℚ) := by exact_mod_cast bounded x
    exact (sub_le_sub_left (div_le_div_of_nonneg_right en (by positivity : 0≤(q:ℚ))) 1).trans h
  have h := uniform_mono low
  rw [uniform_const] at h
  change _ ≤ rate E q at h
  linarith

theorem calibrated_miss (E : A → ℕ) {C : ℕ} (bounded : ∀ a, E a ≤ C) (w k : ℕ) :
    1-rate E (radix w k C) ≤ 1/(2:ℚ)^(k+1) := by
  apply (miss_le E bounded (by unfold radix; positivity)).trans
  apply (div_le_div_iff₀ (by unfold radix; positivity) (by positivity)).mpr
  have b := (Nat.mul_le_mul_left (2^(k+1)) (Nat.le_succ C)).trans (radix_cooling w k C)
  rw [one_mul, mul_comm]
  exact_mod_cast b

theorem half_rate (E : A → ℕ) {C : ℕ} (bounded : ∀ a, E a ≤ C) (w k : ℕ) :
    1/2 ≤ rate E (radix w k C) := by
  have h := calibrated_miss E bounded w k
  have pow2 : (2:ℚ) ≤ 2^(k+1) := by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega : 1≤k+1))
  linarith only [h, one_div_le_one_div_of_le (by norm_num : (0:ℚ)<2) pow2]

theorem partition_band (E : A → ℕ) {C : ℕ} (bound : ∀ a, E a ≤ C) (w k : ℕ) :
    (Fintype.card A : ℚ)/2 ≤ Gibbs.partition E (fugacity (radix w k C)) ∧
    Gibbs.partition E (fugacity (radix w k C)) ≤ Fintype.card A := by
  have npos : (0:ℚ)<Fintype.card A := by exact_mod_cast Fintype.card_pos
  have qpos : 0<radix w k C := by unfold radix; positivity
  have lo := half_rate E bound w k
  have hi := (rate_mem E qpos).2
  change 1/2 ≤ Gibbs.partition E (fugacity (radix w k C)) / Fintype.card A at lo
  change Gibbs.partition E (fugacity (radix w k C)) / Fintype.card A ≤ 1 at hi
  exact ⟨by linarith only [(le_div_iff₀ npos).mp lo], by simpa using (div_le_iff₀ npos).mp hi⟩

/-- A concrete equivalence for using b fair bits as an integer ticket. -/
def bitIndex (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm).trans finFunctionFinEquiv

def digit {b C : ℕ} : (Fin (b*C) → Bool) ≃ Fin ((2^b)^C) :=
  (bitIndex (b*C)).trans (finCongr (pow_mul ..))

/-- One fair bit block supplies the assignment and its independent ticket. -/
def proposalBits (d b C : ℕ) : (Fin (d+b*C) → Bool) ≃ (Fin d → Bool) × Fin ((2^b)^C) :=
  (Fin.appendEquiv d (b*C)).symm.trans ((Equiv.refl _).prodCongr digit)

def hit (E : A → ℕ) (C q : ℕ) (x : A) (u : Fin (q^C)) : Bool :=
  decide (u.val < tickets q C (E x))

/-- The fixed-length tape can end before any proposal is accepted. -/
def run (E : A → ℕ) (C q : ℕ) : List (A × Fin (q^C)) → Option A
  | [] => none
  | (x,u) :: rest => if hit E C q x u then some x else run E C q rest

private def score (g : A → ℚ) (fallback : ℚ) : Option A → ℚ
  | some x => g x
  | none => fallback

private def digitFiber {m n : ℕ} (low : n≤m) : {i : Fin m // i.val<n} ≃ Fin n where
  toFun i := ⟨i.1.val,i.property⟩
  invFun i := ⟨⟨i.val,i.isLt.trans_le low⟩,i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem digit_sum {m n : ℕ} (low : n≤m) (a v : ℚ) :
    (∑ i : Fin m, if i.val<n then a else v) = n*a + ((m:ℚ)-n)*v := by
  have count : (Finset.univ.filter (fun i : Fin m => i.val<n)).card = n := by
    rw [← Fintype.card_subtype, Fintype.card_congr (digitFiber low), Fintype.card_fin]
  have split (i : Fin m) : (if i.val<n then a else v) = (if i.val<n then a-v else 0)+v := by
    split <;> simp
  simp only [split, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, count, Finset.card_univ, Fintype.card_fin]
  ring

/-- Finite law of one actual proposal with a fallback after rejection. -/
theorem trial (E : A → ℕ) {C q : ℕ} (bounded : ∀ x, E x ≤ C) (hq : 1<q) (g : A → ℚ) (v : ℚ) :
    uniform (fun x => uniform (fun u : Fin (q^C) => if hit E C q x u then g x else v)) =
      rate E q * thermal E q g + (1-rate E q)*v := by
  have hq' : (q:ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hq).ne'
  have hM : (Fintype.card A:ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have pos : 0<fugacity q := by
    unfold fugacity
    exact div_pos (by exact_mod_cast (show 0<q-1 by omega)) (by exact_mod_cast (show 0<q by omega))
  have hZ := (Gibbs.partition_pos E pos).ne'
  have one (x : A) : uniform (fun u : Fin (q^C) => if hit E C q x u then g x else v) =
      fugacity q ^ E x * g x + (1-fugacity q ^ E x)*v := by
    simp only [uniform, hit, decide_eq_true_eq, Fintype.card_fin, Nat.cast_pow,
      digit_sum (tickets_le (bounded x) q) (g x) v, tickets_eq (bounded x) (Nat.zero_lt_of_lt hq)]
    field_simp
    ring
  simp only [one]
  simp only [uniform,rate,thermal,Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  unfold Gibbs.partition at hZ ⊢
  field_simp
  ring

/-- Nested averages on independent uniform assignments and tickets for exactly r proposals. -/
def experiment (A : Type*) [Fintype A] (m : ℕ) :
    (r : ℕ) → (List (A × Fin m) → ℚ) → ℚ
  | 0, f => f []
  | r+1, f => uniform (fun x : A => uniform (fun u : Fin m =>
      experiment A m r (fun xs => f ((x,u)::xs))))

private theorem experiment_const {m : ℕ} [NeZero m] (r : ℕ) (v : ℚ) :
    experiment A m r (fun _ => v) = v := by
  induction r with
  | zero => rfl
  | succ r ih => simp [experiment, ih, uniform_const]

/-- The probability-weighted score of the first accepted sample is exactly Gibbs,
with (1-p)^r of the total probability assigned to the fallback. -/
theorem first_law (E : A → ℕ) {C q : ℕ} (bounded : ∀ x, E x ≤ C) (hq : 1<q)
    (g : A → ℚ) (v : ℚ) (r : ℕ) :
    experiment A (q^C) r (fun xs => score g v (run E C q xs)) =
      (1-(1-rate E q)^r)*thermal E q g + (1-rate E q)^r*v := by
  letI : NeZero (q^C) := ⟨(pow_pos (Nat.zero_lt_of_lt hq) _).ne'⟩
  induction r with
  | zero => simp [experiment, run, score]
  | succ r ih =>
    let previous := (1-(1-rate E q)^r)*thermal E q g + (1-rate E q)^r*v
    have each (x : A) (u : Fin (q^C)) :
        experiment A (q^C) r (fun xs => score g v (run E C q ((x,u)::xs))) =
        if hit E C q x u then g x else previous := by
      cases h : hit E C q x u with
      | false => simpa only [run, h, Bool.false_eq_true, if_false, previous] using ih
      | true => simp [run, h, score, experiment_const]
    simp only [experiment, each, trial E bounded hq g previous, previous, pow_succ]
    ring

theorem failure (E : A → ℕ) {C q : ℕ} (bounded : ∀ x, E x ≤ C) (hq : 1<q) (r : ℕ) :
    experiment A (q^C) r (fun xs => if (run E C q xs).isNone then 1 else 0) =
      (1-rate E q)^r := by
  have h := first_law E bounded hq (fun _ => 0) 1 r
  have s (u : Option A) : (if u.isNone then (1:ℚ) else 0) = score (fun _ => 0) 1 u := by cases u <;> rfl
  simpa only [s, thermal, mul_zero, Finset.sum_const_zero, zero_div, zero_mul, zero_add, mul_one] using h

theorem failure_bound (E : A → ℕ) {C : ℕ} (bounded : ∀ x, E x ≤ C) (w k r : ℕ) :
    let q := radix w k C
    experiment A (q^C) r (fun xs => if (run E C q xs).isNone then 1 else 0) ≤ (1/2:ℚ)^r := by
  dsimp only
  have hq : 1<radix w k C := by
    unfold radix
    apply one_lt_pow₀ (by decide)
    unfold bits; omega
  rw [failure E bounded hq]
  have nonneg := sub_nonneg.mpr (rate_mem E (Nat.zero_lt_of_lt hq)).2
  have half := half_rate E bounded w k
  exact pow_le_pow_left₀ nonneg (by linarith) r

/-- A polynomial fair-bit budget on the original verifier parameters. -/
theorem verifier_bits (V : Machine) (x : Word) (s p : Polynomial ℕ) (k : ℕ) :
    let n := x.length
    let f := ParsimoniousCNF.verifierCNF V x (s.eval n) (p.eval n)
    let sites := HistoryCNF.siteCount V
    let clock := p+p+1
    let d := HistoryCNF.variableCount sites (s.eval n) (p.eval n+p.eval n+1)
    let v := HistoryCNF.variablePolynomial sites s clock
    let r := ParsimoniousCNF.recordPolynomial sites s clock
    d + bits (s.eval n) k f.length * f.length ≤ (v + (s+Polynomial.C k+r+2)*r).eval n := by
  dsimp only
  let clock := p+p+1
  let f := ParsimoniousCNF.verifierCNF V x (s.eval x.length) (p.eval x.length)
  let r := ParsimoniousCNF.recordPolynomial (HistoryCNF.siteCount V) s clock
  have bound : f.length ≤ r.eval x.length := by
    have h := (ParsimoniousCNF.polynomial_size V.device (HistoryCNF.siteIndex V) x s clock).1
    have hc : clock.eval x.length = p.eval x.length + p.eval x.length + 1 := by simp [clock]
    rw [hc] at h
    exact h
  have hb : bits (s.eval x.length) k f.length ≤ s.eval x.length + k + r.eval x.length + 2 := by
    unfold bits; omega
  have size := Nat.mul_le_mul hb bound
  simpa [f, r, clock, HistoryCNF.variablePolynomial, HistoryCNF.variableCount] using
    (Nat.add_le_add_left size (HistoryCNF.variableCount (HistoryCNF.siteCount V) (s.eval x.length)
      (p.eval x.length + p.eval x.length+1)))

/-- Exact finite expected number of attempted proposals, truncated after r draws. -/
def attempts (p : ℚ) : ℕ → ℚ
  | 0 => 0
  | r+1 => 1 + (1-p)*attempts p r

theorem expected_at_most_two (E : A → ℕ) {C : ℕ} (bounded : ∀ x, E x ≤ C) (w k r : ℕ) :
    attempts (rate E (radix w k C)) r ≤ 2 := by
  have half := half_rate E bounded w k
  have pos : 0 < radix w k C := by unfold radix; positivity
  have nonneg := sub_nonneg.mpr (rate_mem E pos).2
  induction r with
  | zero => norm_num [attempts]
  | succ r ih =>
    have h := mul_le_mul_of_nonneg_left ih nonneg
    change 1 + _ ≤ 2
    linarith

end PhysicalPnp.HotSampling
