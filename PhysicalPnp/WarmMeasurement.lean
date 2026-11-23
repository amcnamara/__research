import PhysicalPnp.WarmParity
import PhysicalPnp.Precision

/-! A finite experiment for measuring a warm partition sum and a bound on
distinguishing two hidden parity pins from independent outcomes. -/

namespace PhysicalPnp.WarmMeasurement

open Warm

variable {A : Type*} [Fintype A]

/-- Every configuration receives the same number of equally likely tickets. -/
abbrev Trial (A : Type*) (C a : ℕ) := A × Fin (denominator a ^ C)

def tickets (e C a : ℕ) := a^e * denominator a ^ (C-e)

def hit (E : A → ℕ) (C a : ℕ) (u : Trial A C a) : Bool :=
  decide (u.2.val < tickets (E u.1) C a)

private theorem tickets_le {e C : ℕ} (bound : e ≤ C) (a : ℕ) :
    tickets e C a ≤ denominator a ^ C := by
  unfold tickets
  calc
    _ ≤ denominator a ^ e * denominator a ^ (C-e) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold denominator; omega) _)
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le bound]

/-- For a fixed configuration the accepted tickets are exactly the first
`tickets (E v) C a` indices. -/
def hitEquiv (E : A → ℕ) {C : ℕ} (bound : ∀ v, E v ≤ C) (a : ℕ) :
    {u : Trial A C a // hit E C a u = true} ≃ Σ v : A, Fin (tickets (E v) C a) where
  toFun u := ⟨u.1.1, ⟨u.1.2.val, of_decide_eq_true u.property⟩⟩
  invFun u := ⟨(u.1, ⟨u.2.val, u.2.isLt.trans_le (tickets_le (bound u.1) a)⟩),
    by simpa only [hit, decide_eq_true_eq] using u.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem hit_count (E : A → ℕ) {C : ℕ} (bound : ∀ v, E v ≤ C) (a : ℕ) :
    Fintype.card {u : Trial A C a // hit E C a u = true} = numerator E C a := by
  rw [Fintype.card_congr (hitEquiv E bound a), Fintype.card_sigma]
  simp [numerator, tickets]

def bias (E : A → ℕ) (a : ℕ) : ℚ :=
  Gibbs.partition E (parameter a) / Fintype.card A

/-- The probability of a one is the partition sum divided by the number of
configurations when the configuration and ticket are uniform and independent. -/
theorem trial_probability [Nonempty A] (E : A → ℕ) {C : ℕ}
    (bound : ∀ v, E v ≤ C) (a : ℕ) :
    (Fintype.card {u : Trial A C a // hit E C a u = true} : ℚ) /
      Fintype.card (Trial A C a) = bias E a := by
  have hN : (Fintype.card A : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hb : (denominator a : ℚ) ≠ 0 := by unfold denominator; positivity
  rw [hit_count E bound, numerator_eq E bound, Fintype.card_prod, Fintype.card_fin]
  push_cast
  unfold bias
  field_simp
  ring

/-- A variable number of independent b-way digits realizes the same conditional
coin. Each of the e digits must land in its first a positions. -/
def passingDigits (a e : ℕ) :
    {d : Fin e → Fin (denominator a) // ∀ i, (d i).val < a} ≃ (Fin e → Fin a) where
  toFun d i := ⟨(d.1 i).val, d.2 i⟩
  invFun d := ⟨fun i => ⟨(d i).val, (d i).isLt.trans_le (by unfold denominator; omega)⟩,
    fun i => (d i).isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem digit_probability (a e : ℕ) :
    (Fintype.card {d : Fin e → Fin (denominator a) // ∀ i, (d i).val < a} : ℚ) /
      Fintype.card (Fin e → Fin (denominator a)) = parameter a ^ e := by
  rw [Fintype.card_congr (passingDigits a e)]
  simp [Fintype.card_fun, parameter, div_pow]

/-- Sufficient absolute accuracy of a normalized reading for any total bounded
verifier. The decoder multiplies the reading by the known configuration count. -/
theorem read_witness_count (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p)
    (r : ℚ) :
    let t := p+p+1
    let C := Verification.terms t
    let a := modulus s
    let N : ℚ := Fintype.card (Thermal.Configuration V s t)
    |r - bias (@Thermal.cost V x s t) a| < (1/2) / (N * (denominator a : ℚ)^C) →
      (readInteger C a (r*N)).toNat % a = Fintype.card (Thermal.AcceptingCertificates V x s p) := by
  dsimp only
  intro accuracy
  set t := p+p+1
  set N := (Fintype.card (Thermal.Configuration V s t) : ℚ)
  have hN : 0 < N := by
    dsimp [N]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Thermal.Configuration V s t))
  have hb : 0 < (denominator (modulus s) : ℚ)^Verification.terms t := by
    unfold denominator; positivity
  apply Warm.read_witness_count V x s p total
  have scaled := (lt_div_iff₀ (mul_pos hN hb)).mp accuracy
  unfold bias at scaled
  change |r - Gibbs.partition _ _ / N| * _ < _ at scaled
  rw [← mul_assoc, ← abs_of_pos hN, ← abs_mul, abs_of_pos hN, sub_mul, div_mul_cancel₀ _ hN.ne'] at scaled
  exact (lt_div_iff₀ hb).mpr scaled

theorem bias_mem (E : A → ℕ) [Nonempty A] (a : ℕ) : bias E a ∈ Set.Icc (0:ℚ) 1 := by
  have N : (0 : ℚ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have z0 : 0 ≤ parameter a := by unfold parameter denominator; positivity
  have z1 : parameter a ≤ 1 := by
    apply (div_le_one (by unfold denominator; positivity : 0 < (denominator a : ℚ))).mpr
    exact_mod_cast (show a ≤ denominator a by unfold denominator; omega)
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun v _ => pow_nonneg z0 (E v)) N.le
  · apply (div_le_one N).mpr
    exact (Finset.sum_le_sum (s := Finset.univ) fun v _ => pow_le_one₀ z0 z1 (n := E v)).trans_eq
      (by simp)

open Precision

/-- Joint randomized postprocessing of the complete ordered bit transcript. -/
def fromTranscript : (t : ℕ) → ((Fin t → Bool) → Probability) → ShotTest t
  | 0, f => .leaf (f Fin.elim0)
  | t+1, f => .shot (fromTranscript t (fun tail => f (Fin.cons false tail)))
                    (fromTranscript t (fun tail => f (Fin.cons true tail)))

/-- The private acceptance probability selected after a particular transcript. -/
def atTranscript : {t : ℕ} → ShotTest t → (Fin t → Bool) → Probability
  | _, .leaf yes, _ => yes
  | _, .shot miss hit, d =>
    if d 0 then atTranscript hit (Fin.tail d) else atTranscript miss (Fin.tail d)

theorem realizes_decoder (t : ℕ) (f : (Fin t → Bool) → Probability) (d : Fin t → Bool) :
    atTranscript (fromTranscript t f) d = f d := by
  induction t with
  | zero => exact congrArg f (Subsingleton.elim _ _)
  | succ t ih =>
    cases first : d 0 <;> simp only [fromTranscript, atTranscript, first, Bool.false_eq_true,
      if_false, if_true, ih] <;> rw [← first, Fin.cons_self_tail]

private theorem accept_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {t : ℕ}
    (test : ShotTest t) : 0 ≤ test.accept p := by
  induction test with
  | leaf a => exact a.property.1
  | shot miss hit hm hh => exact add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) hm) (mul_nonneg hp.1 hh)

/-- Couple the two Bernoulli sources so one fresh pair disagrees with
probability p-q. A joint decision can differ only after a disagreement. -/
theorem coupled_shots {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (ordered : q ≤ p) {t : ℕ} (test : ShotTest t) :
    |test.accept p - test.accept q| ≤ 1 - (1-(p-q))^t := by
  induction test with
  | leaf _ => simp [ShotTest.accept]
  | @shot t miss hit hm hh =>
    have cross : |hit.accept p - miss.accept q| ≤ 1 := by
      apply abs_le.mpr
      constructor <;> linarith only [hit.accept_le_one hp, miss.accept_le_one hq,
        accept_nonneg hp hit, accept_nonneg hq miss]
    have missProb := sub_nonneg.mpr hp.2
    have changeProb := sub_nonneg.mpr ordered
    calc
      _ = |(1-p)*(miss.accept p - miss.accept q) + q*(hit.accept p - hit.accept q)
            + (p-q)*(hit.accept p - miss.accept q)| := by
        change |((1-p)*miss.accept p + p*hit.accept p) - ((1-q)*miss.accept q + q*hit.accept q)| = _
        congr 1
        ring
      _ ≤ |(1-p)*(miss.accept p - miss.accept q)| + |q*(hit.accept p - hit.accept q)|
            + |(p-q)*(hit.accept p - miss.accept q)| :=
        (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
      _ ≤ (1-p)*(1-(1-(p-q))^t) + q*(1-(1-(p-q))^t) + (p-q)*1 := by
        simp only [abs_mul, abs_of_nonneg missProb, abs_of_nonneg hq.1, abs_of_nonneg changeProb]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hm missProb)
          (mul_le_mul_of_nonneg_left hh hq.1)) (mul_le_mul_of_nonneg_left cross changeProb)
      _ = _ := by rw [pow_succ]; ring

/-- The union bound for discrepancies in an arbitrary randomized shot test. -/
theorem shot_gap {p q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (ordered : q ≤ p) {t : ℕ} (test : ShotTest t) :
    |test.accept p - test.accept q| ≤ t * (p-q) := by
  refine (coupled_shots hp hq ordered test).trans ?_
  have bernoulli := one_add_mul_sub_le_pow (a := 1-(p-q)) (by linarith only [hp.2, hq.1]) t
  linarith only [bernoulli]

theorem wire_card (n : ℕ) : Fintype.card (WarmParity.Wire n) = 3^n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card (Option Bool × WarmParity.Wire n) = _
    rw [Fintype.card_prod, ih, pow_succ]
    simp [Nat.mul_comm]

theorem parity_bias_gap (n a : ℕ) :
    bias (WarmParity.energy n false) a - bias (WarmParity.energy n true) a =
      ((a:ℚ)+1) / ((3:ℚ)^n * (denominator a : ℚ)^(n+1)) := by
  unfold bias
  rw [← sub_div, wire_card]
  change (WarmParity.weight n false _ - WarmParity.weight n true _) / _ = _
  rw [WarmParity.attained_spacing, div_div, mul_comm]
  push_cast
  rfl

/-- Worst-case error at most one third on the two hidden pins demands this
many independent reports, with arbitrary joint randomized postprocessing. -/
theorem parity_shot_budget (n a : ℕ) {t : ℕ} (test : ShotTest t)
    (yes : 2/3 ≤ test.accept ((bias (WarmParity.energy n false) a : ℚ) : ℝ))
    (no : test.accept ((bias (WarmParity.energy n true) a : ℚ) : ℝ) ≤ 1/3) :
    3^n * denominator a ^ (n+1) ≤ 3*t*(a+1) := by
  letI : Nonempty (WarmParity.Wire n) := Fintype.card_pos_iff.mp (by rw [wire_card]; positivity)
  have prob (pin : Bool) : ((bias (WarmParity.energy n pin) a : ℚ) : ℝ) ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨lo, hi⟩ := bias_mem (WarmParity.energy n pin) a
    exact ⟨by exact_mod_cast lo, by exact_mod_cast hi⟩
  have diff : ((bias (WarmParity.energy n false) a : ℚ) : ℝ)
      - ((bias (WarmParity.energy n true) a : ℚ) : ℝ) =
      ((a:ℝ)+1) / ((3:ℝ)^n * (denominator a : ℝ)^(n+1)) := by
    have h := congrArg (fun r : ℚ => (r : ℝ)) (parity_bias_gap n a)
    push_cast at h
    exact h
  have ordered := sub_nonneg.mp (show 0 ≤ ((bias (WarmParity.energy n false) a : ℚ) : ℝ)
      - ((bias (WarmParity.energy n true) a : ℚ) : ℝ) by rw [diff]; unfold denominator; positivity)
  have bound := (le_abs_self _).trans (shot_gap (prob false) (prob true) ordered test)
  rw [diff] at bound
  have need : (1:ℝ)/3 ≤ t * (((a:ℝ)+1) / ((3:ℝ)^n * (denominator a : ℝ)^(n+1))) := by
    linarith only [yes, no, bound]
  rw [← mul_div_assoc, le_div_iff₀ (by unfold denominator; positivity)] at need
  have realBound : (3:ℝ)^n * (denominator a : ℝ)^(n+1) ≤ 3*t*((a:ℝ)+1) := by linarith only [need]
  exact_mod_cast realBound

end PhysicalPnp.WarmMeasurement
