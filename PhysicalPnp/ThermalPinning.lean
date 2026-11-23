import PhysicalPnp.HotSampling
import PhysicalPnp.ThermalNormalization
import Mathlib.Algebra.Order.Floor.Semiring

/-! Reconstruct the exact high-temperature normalization using only single-spin
occupation probabilities under successive known pins. -/

namespace PhysicalPnp.ThermalPinning

open HotReadout HotSampling

abbrev Bits (d : ℕ) := Fin d → Bool

def sector {d : ℕ} (E : Bits (d+1) → ℕ) (b : Bool) (a : Bits d) := E (Fin.cons b a)

theorem split_partition {d : ℕ} (E : Bits (d+1) → ℕ) (z : ℚ) :
    Gibbs.partition E z = Gibbs.partition (sector E false) z + Gibbs.partition (sector E true) z := by
  unfold Gibbs.partition
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => Bool)).sum_comp (fun x => z^E x),
    Fintype.sum_prod_type,Fintype.sum_bool]
  exact add_comm _ _

/-- The probability that the next spin is zero, conditional on the preceding
pins already built into E. -/
def marginal {d : ℕ} (E : Bits (d+1) → ℕ) (z : ℚ) : ℚ :=
  Gibbs.partition (sector E false) z / Gibbs.partition E z

/-- Pin one more zero after each reading. The list always has exactly d entries. -/
def readings : (d : ℕ) → (Bits d → ℕ) → ℚ → List ℚ
  | 0, _, _ => []
  | d+1, E, z => marginal E z :: readings d (sector E false) z

theorem reading_count (d : ℕ) (E : Bits d → ℕ) (z : ℚ) : (readings d E z).length=d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [readings,ih]

theorem product_identity (d : ℕ) (E : Bits d → ℕ) {z : ℚ} (pos : 0<z) :
    (readings d E z).prod = ThermalNormalization.point E z (fun _ => false) := by
  induction d with
  | zero =>
    simp only [readings,List.prod_nil,ThermalNormalization.point,Gibbs.partition,Fintype.sum_unique]
    apply (eq_div_iff (pow_pos pos _).ne').mpr
    rw [one_mul]
    exact congrArg (fun a : Bits 0 => z^E a) (Subsingleton.elim _ _)
  | succ d ih =>
    simp only [readings,List.prod_cons,ih,ThermalNormalization.point,marginal]
    have fill : Fin.cons false (fun _ : Fin d => false) = fun _ => false := by
      funext i; cases i using Fin.cases <;> rfl
    rw [sector,fill]
    have left := (Gibbs.partition_pos (sector E false) pos).ne'
    have full := (Gibbs.partition_pos E pos).ne'
    field_simp
    ring

theorem reconstruct {d : ℕ} (E : Bits d → ℕ) {z : ℚ} (pos : 0<z) :
    z^(E (fun _ => false)) / (readings d E z).prod = Gibbs.partition E z := by
  rw [product_identity _ _ pos,ThermalNormalization.exact_normalization _ pos]

private theorem qlarge (w k C : ℕ) : 1<radix w k C := by
  unfold radix
  apply one_lt_pow₀ (by decide)
  unfold bits; omega

private theorem positive (w k C : ℕ) : 0<fugacity (radix w k C) := by
  have q := qlarge w k C
  unfold fugacity
  apply div_pos
  · exact_mod_cast (show 0<radix w k C-1 by omega)
  · exact_mod_cast (show 0<radix w k C by omega)

/-- All readings along this sequence of pins have constant-sized probability,
even when the all-zero configuration itself has exponentially small probability. -/
theorem conditioned_band {d C : ℕ} (E : Bits d → ℕ) (bound : ∀ a, E a ≤ C) (w k : ℕ) :
    ∀ r ∈ readings d E (fugacity (radix w k C)), r ∈ Set.Icc (1/3 : ℚ) (2/3) := by
  let q := radix w k C
  have pos := positive w k C
  induction d with
  | zero => simp [readings]
  | succ d ih =>
    intro r mem
    rcases List.mem_cons.mp mem with eq | tail
    · subst r
      let Z (b : Bool) := Gibbs.partition (sector E b) (fugacity q)
      have estimates (b : Bool) : (2:ℚ)^d/2 ≤ Z b ∧ Z b ≤ (2:ℚ)^d := by
        simpa [Z,Bits,q] using (partition_band (sector E b) (C := C) (fun a => bound (Fin.cons b a)) w k)
      have both : 0<Z false+Z true :=
        add_pos (Gibbs.partition_pos _ pos) (Gibbs.partition_pos _ pos)
      change 1/3 ≤ marginal E (fugacity q) ∧ marginal E (fugacity q) ≤ 2/3
      rw [marginal,split_partition]
      change 1/3 ≤ Z false/(Z false+Z true) ∧ Z false/(Z false+Z true) ≤ 2/3
      rw [le_div_iff₀ both,div_le_iff₀ both]
      obtain ⟨fl,fh⟩ := estimates false
      obtain ⟨tl,th⟩ := estimates true
      constructor <;> linarith
    · exact ih (sector E false) (fun a => bound (Fin.cons false a)) r tail

theorem numerator_bound {d C : ℕ} (E : Bits d → ℕ) (bound : ∀ a, E a ≤ C) (q : ℕ) :
    numerator E C q ≤ 2^d * q^C := by
  calc
    _ ≤ ∑ _ : Bits d, q^C := Finset.sum_le_sum fun a _ => tickets_le (bound a) q
    _ = _ := by simp [Bits]

/-- Every local probability is a ratio of integers with a known bit budget. -/
theorem marginal_fraction {d C q : ℕ} (E : Bits (d+1) → ℕ) (bound : ∀ a, E a ≤ C) (hq : 0<q) :
    marginal E (fugacity q) =
      (numerator (sector E false) C q : ℚ) / numerator E C q ∧
      numerator E C q ≤ 2^(d+1)*q^C := by
  refine ⟨?_,numerator_bound E bound q⟩
  rw [numerator_eq (sector E false) (fun a => bound (Fin.cons false a)) hq, numerator_eq E bound hq]
  have pos : (0:ℚ)<q := by exact_mod_cast hq
  exact (mul_div_mul_right _ _ (pow_pos pos _).ne').symm

/-- Recover the integer used by the verifier directly from the single-spin readings. -/
def readNumerator {d : ℕ} (E : Bits d → ℕ) (C q : ℕ) : ℕ :=
  ⌊(fugacity q ^ E (fun _ => false) / (readings d E (fugacity q)).prod) * (q:ℚ)^C⌋₊

theorem read_correct {d C q : ℕ} (E : Bits d → ℕ) (bound : ∀ a, E a ≤ C) (hq : 1<q) :
    readNumerator E C q = numerator E C q := by
  have small : (0:ℚ)<fugacity q := by
    unfold fugacity
    exact div_pos (by exact_mod_cast (show 0<q-1 by omega)) (by exact_mod_cast (show 0<q by omega))
  rw [readNumerator,reconstruct E small, ← numerator_eq E bound (Nat.zero_lt_of_lt hq), Nat.floor_natCast]

theorem verifier_read (V : Machine) (x : Word) (s t k : ℕ) (total : Thermal.TotalAt V x s t) :
    let f := ParsimoniousCNF.verifierCNF V x s t
    let q := radix s k f.length
    readNumerator (violations f) f.length q % (q-1) = Fintype.card (Thermal.AcceptingCertificates V x s t) := by
  dsimp only
  rw [read_correct _ (violations_le _) (qlarge ..)]
  exact verifier_count V x s t k total

end PhysicalPnp.ThermalPinning
