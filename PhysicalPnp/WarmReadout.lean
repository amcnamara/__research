import PhysicalPnp.GroundCount
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp

/-! A warm rational partition sum encodes the number of accepting certificates
in a modular residue. The size and resolution of this readout can be made explicit. -/

namespace PhysicalPnp.Warm

variable {A : Type*} [Fintype A]

def denominator (a : ℕ) := 2*a+1

def parameter (a : ℕ) : ℚ := (a : ℚ) / denominator a

/-- Clearing the common denominator in the partition sum, for energy budget C. -/
def numerator (E : A → ℕ) (C a : ℕ) : ℕ :=
  ∑ v, a ^ E v * denominator a ^ (C - E v)

theorem numerator_eq (E : A → ℕ) {C : ℕ} (bound : ∀ v, E v ≤ C) (a : ℕ) :
    (numerator E C a : ℚ) =
    Gibbs.partition E (parameter a) * (denominator a : ℚ)^C := by
  have hb : (denominator a : ℚ) ≠ 0 := by unfold denominator; positivity
  simp only [numerator, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Gibbs.partition, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro v _
  rw [show C = (C - E v) + E v from (Nat.sub_add_cancel (bound v)).symm] at ⊢
  rw [Nat.add_sub_cancel, pow_add, parameter, div_pow]
  field_simp
  ring

private theorem sum_congr_mod {ι : Type*} (S : Finset ι) {a : ℕ} {f g : ι → ℕ}
    (h : ∀ i, f i ≡ g i [MOD a]) : S.sum f ≡ S.sum g [MOD a] := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert i S hi ih => simpa [hi] using (h i).add ih

theorem ground_residue (E : A → ℕ) (C a : ℕ) :
    numerator E C a ≡ Fintype.card {v : A // E v = 0} [MOD a] := by
  classical
  have hb : denominator a ≡ 1 [MOD a] := by
    simp [denominator, Nat.ModEq, Nat.add_mod]
  have term (v : A) : a ^ E v * denominator a ^ (C-E v) ≡ (if E v = 0 then 1 else 0) [MOD a] := by
    by_cases zero : E v = 0
    · simpa [zero] using hb.pow C
    · simp only [if_neg zero]
      apply Nat.modEq_zero_iff_dvd.mpr
      exact dvd_mul_of_dvd_left (dvd_pow_self _ zero) _
  simpa [numerator, Fintype.card_subtype] using sum_congr_mod Finset.univ term

def modulus (s : ℕ) := 2^(s+1)

theorem parameter_band (s : ℕ) : 2/5 ≤ parameter (modulus s) ∧ parameter (modulus s) < 1/2 := by
  have a2 : 2 ≤ modulus s := by
    unfold modulus
    calc
      2 = 2^1 := by simp
      _ ≤ 2^(s+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hc : (2 : ℚ) ≤ modulus s := by exact_mod_cast a2
  simp only [parameter, denominator, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  exact ⟨(div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith),
    (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)⟩

/-- The residue of one integer is the exact number of accepting certificates.
The fugacity remains between 2/5 and 1/2 for all inputs. -/
theorem verifier_residue (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p) :
    let t := p+p+1
    numerator (@Thermal.cost V x s t) (Verification.terms t) (modulus s) % modulus s =
      Fintype.card (Thermal.AcceptingCertificates V x s p) := by
  dsimp only
  have h := ground_residue (@Thermal.cost V x s (p+p+1)) (Verification.terms (p+p+1)) (modulus s)
  change _ % _ = (Fintype.card (Thermal.Ground V x s (p+p+1))) % _ at h
  rw [Thermal.ground_count V x s p total] at h
  refine h.trans (Nat.mod_eq_of_lt ?_)
  have bound := Fintype.card_subtype_le
    (fun c : Thermal.Certificate s => (V.run (V.initial x (Thermal.word c)) p).control = .halt true)
  have size := Thermal.certificate_count s
  exact lt_of_le_of_lt bound (by unfold modulus; omega)

theorem residue_decides (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p) :
    let t := p+p+1
    0 < numerator (@Thermal.cost V x s t) (Verification.terms t) (modulus s) % modulus s ↔
      Thermal.Accepts V x s p := by
  dsimp only
  rw [verifier_residue V x s p total, Fintype.card_pos_iff]
  constructor
  · rintro ⟨c, hit⟩
    exact ⟨Thermal.word c, Thermal.word_bound c, hit⟩
  · rintro ⟨w, bound, yes⟩
    exact ⟨Thermal.encodeWord w bound, by simpa using yes⟩

theorem numerator_bound (E : A → ℕ) {C : ℕ} (bound : ∀ v, E v ≤ C) (a : ℕ) :
    numerator E C a ≤ Fintype.card A * denominator a ^ C := by
  unfold numerator
  calc
    _ ≤ ∑ _ : A, denominator a ^ C := by
      apply Finset.sum_le_sum
      intro v _
      calc
        _ ≤ denominator a ^ E v * denominator a ^ (C-E v) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by unfold denominator; omega) _)
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le (bound v)]
    _ = _ := by simp

theorem bit_bound (V : Machine) (x : Word) (s t : ℕ) :
    numerator (@Thermal.cost V x s t) (Verification.terms t) (modulus s) ≤
      2^(Thermal.indexBits V s t + (s+3)*Verification.terms t) := by
  have b : denominator (modulus s) ≤ 2^(s+3) := by
    unfold denominator modulus
    have pos : 0 < 2^(s+1) := pow_pos (by decide) _
    rw [show s+3 = (s+1)+2 by omega, pow_add 2 (s+1) 2]
    change 2 * 2^(s+1) + 1 ≤ 2^(s+1)*4
    omega
  rw [pow_add, pow_mul]
  exact (numerator_bound _ (fun v => Verification.energy_le_term_count ..) _).trans
    (Nat.mul_le_mul (Thermal.config_count_bound V s t) (Nat.pow_le_pow_left b _))

theorem readout_exponent (V : Machine) (s clock : Polynomial ℕ) (n : ℕ) :
    Thermal.indexBits V (s.eval n) (clock.eval n) + (s.eval n+3)*Verification.terms (clock.eval n) =
      (s + 1 + Polynomial.C (Fintype.card V.Site) * (clock+1)^2 +
        (s+3)*((clock+1)^2+1)).eval n := by
  simp [Thermal.indexBits, Verification.terms, Polynomial.eval_pow]

/-- Round the reported partition sum after clearing its known grid denominator. -/
def readInteger (C a : ℕ) (y : ℚ) : ℤ := ⌊y * (denominator a : ℚ)^C + 1/2⌋

theorem read_integer_correct (E : A → ℕ) {C : ℕ} (bound : ∀ v, E v ≤ C) (a : ℕ) {y : ℚ}
    (accuracy : |y - Gibbs.partition E (parameter a)| < (1/2) / (denominator a : ℚ)^C) :
    readInteger C a y = (numerator E C a : ℤ) := by
  have hd : 0 < (denominator a : ℚ)^C := by unfold denominator; positivity
  have e : |(y - Gibbs.partition E (parameter a)) * (denominator a : ℚ)^C| < 1/2 := by
    rw [abs_mul, abs_of_pos hd]
    exact (lt_div_iff₀ hd).mp accuracy
  rw [sub_mul, ← numerator_eq E bound a] at e
  obtain ⟨lower, upper⟩ := abs_lt.mp e
  rw [readInteger, Int.floor_eq_iff]
  simp only [Int.cast_natCast]
  constructor <;> linarith

theorem read_witness_count (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p)
    {y : ℚ} (accuracy :
      |y - Gibbs.partition (@Thermal.cost V x s (p+p+1)) (parameter (modulus s))| <
      (1/2) / (denominator (modulus s) : ℚ) ^ Verification.terms (p+p+1)) :
    (readInteger (Verification.terms (p+p+1)) (modulus s) y).toNat % modulus s =
      Fintype.card (Thermal.AcceptingCertificates V x s p) := by
  rw [read_integer_correct (C := Verification.terms (p+p+1)) _ (fun v =>
    Verification.energy_le_term_count ..) _ accuracy, Int.toNat_natCast]
  exact verifier_residue V x s p total

/-- The known number of configurations determines a second residue of the numerator. -/
theorem size_congruence (E : A → ℕ) {C : ℕ} (bounded : ∀ v, E v ≤ C) (a : ℕ) :
    numerator E C a ≡ Fintype.card A * denominator a ^ C [MOD a+1] := by
  have same : a ≡ denominator a [MOD a+1] := by
    change a % (a+1) = denominator a % (a+1)
    rw [show denominator a = a+(a+1) by unfold denominator; omega, Nat.add_mod_right]
  have term (v : A) : a ^ E v * denominator a ^ (C-E v) ≡ denominator a ^ C [MOD a+1] := by
    have m := (same.pow (E v)).mul_right (denominator a ^ (C-E v))
    simpa only [← pow_add, Nat.add_sub_of_le (bounded v)] using m
  simpa [numerator] using sum_congr_mod Finset.univ term

/-- Two different readings of equal-size spaces with the same integer energy ceiling
must be separated by at least one step of their common arithmetic grid. -/
theorem equal_size_spacing {B : Type*} [Fintype B] (E : A → ℕ) (F : B → ℕ)
    {C : ℕ} (eBound : ∀ v, E v ≤ C) (fBound : ∀ v, F v ≤ C)
    (size : Fintype.card A = Fintype.card B) (a : ℕ)
    (less : Gibbs.partition E (parameter a) < Gibbs.partition F (parameter a)) :
    Gibbs.partition E (parameter a) + ((a:ℚ)+1) / (denominator a : ℚ)^C ≤
      Gibbs.partition F (parameter a) := by
  have hd : 0 < (denominator a : ℚ)^C := by unfold denominator; positivity
  have order : numerator E C a < numerator F C a := by
    have r := mul_lt_mul_of_pos_right less hd
    rw [← numerator_eq E eBound, ← numerator_eq F fBound] at r
    exact_mod_cast r
  have modE := size_congruence E eBound a
  rw [size] at modE
  have divides := (Nat.modEq_iff_dvd' order.le).mp (modE.trans (size_congruence F fBound a).symm)
  have gap := Nat.le_of_dvd (Nat.sub_pos_of_lt order) divides
  have step : numerator E C a + (a+1) ≤ numerator F C a := by omega
  have cast : (numerator E C a : ℚ) + ((a:ℚ)+1) ≤ numerator F C a := by exact_mod_cast step
  rw [numerator_eq E eBound, numerator_eq F fBound] at cast
  apply le_of_mul_le_mul_right ?_ hd
  rwa [add_mul, div_mul_cancel₀ _ hd.ne']

theorem partition_calibration (E : A → ℕ) {C : ℕ} (bound : ∀ v, E v ≤ C)
    {z u : ℚ} (hz : z ∈ Set.Icc 0 1) (hu : u ∈ Set.Icc 0 1) :
    |Gibbs.partition E z - Gibbs.partition E u| ≤
      (Fintype.card A : ℚ) * C * |z-u| := by
  have point (v : A) : |z^E v-u^E v| ≤ |z-u| * (C : ℚ) := by
    refine (abs_pow_sub_pow_le z u (E v)).trans ?_
    have limit : max |z| |u| ≤ 1 := by
      rw [abs_of_nonneg hz.1, abs_of_nonneg hu.1]
      exact max_le hz.2 hu.2
    have nonneg : 0 ≤ max |z| |u| := (abs_nonneg z).trans (le_max_left ..)
    exact (mul_le_of_le_one_right (by positivity) (pow_le_one₀ nonneg limit)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast bound v) (abs_nonneg _))
  rw [Gibbs.partition, Gibbs.partition, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ v : A, |z^E v-u^E v| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _ : A, |z-u| * (C : ℚ) := Finset.sum_le_sum fun v _ => point v
    _ = _ := by simp; ring

theorem calibrated_readout (V : Machine) (x : Word) (s p : ℕ) (total : Thermal.TotalAt V x s p)
    {u y : ℚ} (bath : u ∈ Set.Icc 0 1) :
    let t := p+p+1
    let C := Verification.terms t
    let a := modulus s
    let allowance := (1/4 : ℚ) / (denominator a : ℚ)^C
    |y - Gibbs.partition (@Thermal.cost V x s t) u| < allowance →
    (Fintype.card (Thermal.Configuration V s t) : ℚ) * C * |u-parameter a| ≤ allowance →
    (readInteger C a y).toNat % a = Fintype.card (Thermal.AcceptingCertificates V x s p) := by
  dsimp only
  intro read calibration
  apply read_witness_count V x s p total
  have band := parameter_band s
  have changeZ := partition_calibration (@Thermal.cost V x s (p+p+1))
    (C := Verification.terms (p+p+1)) (fun v => Verification.energy_le_term_count ..)
    bath (show parameter (modulus s) ∈ Set.Icc 0 1 from ⟨by linarith [band.1], by linarith [band.2]⟩)
  have three := abs_sub_le y (Gibbs.partition (@Thermal.cost V x s (p+p+1)) u)
    (Gibbs.partition (@Thermal.cost V x s (p+p+1)) (parameter (modulus s)))
  have sum := add_lt_add_of_lt_of_le read (changeZ.trans calibration)
  exact (three.trans_lt sum).trans_eq (by ring)

/-- The warm decision uses only the positivity of the residue, on the original binary input. -/
def residueLanguage (V : Machine) (s p : Polynomial ℕ) : Language := fun x =>
  let w := s.eval x.length
  let d := p.eval x.length
  let t := d+d+1
  decide (0 < numerator (@Thermal.cost V x w t) (Verification.terms t) (modulus w) % modulus w)

theorem p_equals_np_iff_warm_residue :
    PEqualsNP ↔ ∀ (V : Machine) (s p : Polynomial ℕ),
      (∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) → InP (residueLanguage V s p) := by
  have same (V : Machine) (s p : Polynomial ℕ)
      (h : ∀ x, Thermal.TotalAt V x (s.eval x.length) (p.eval x.length)) :
      residueLanguage V s p = Thermal.prediction V s p := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simpa only [residueLanguage, decide_eq_true_eq] using
      (residue_decides V x _ _ (h x)).trans (Thermal.prediction_iff V s p x (h x)).symm
  rw [Thermal.p_equals_np_iff_thermal_prediction]
  exact ⟨fun solve V s p h => (same V s p h).symm ▸ solve V s p h,
    fun solve V s p h => same V s p h ▸ solve V s p h⟩

end PhysicalPnp.Warm
