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

end PhysicalPnp.Warm
