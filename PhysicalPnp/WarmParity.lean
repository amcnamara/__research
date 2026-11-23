import PhysicalPnp.WarmReadout

/-! A finite parity readout attains the minimum spacing between different
warm partition sums for equal-sized spaces and a common energy ceiling. -/

namespace PhysicalPnp.WarmParity

open Warm

/-- A neutral site or either of two types of fault. Each fault toggles one parity bit. -/
def Wire : ℕ → Type
  | 0 => Unit
  | n+1 => Option Bool × Wire n

private def wireFinite : (n : ℕ) → Fintype (Wire n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => letI := wireFinite n; inferInstanceAs (Fintype (Option Bool × Wire n))

instance (n : ℕ) : Fintype (Wire n) := wireFinite n

/-- Count faults, then charge one additional unit if their parity differs from the pin. -/
def energy : (n : ℕ) → Bool → Wire n → ℕ
  | 0, oddPin, _ => if oddPin then 1 else 0
  | n+1, oddPin, (none, rest) => energy n oddPin rest
  | n+1, oddPin, (some _, rest) => energy n (!oddPin) rest + 1

theorem budget (n : ℕ) (pin : Bool) (w : Wire n) : energy n pin w ≤ n+1 := by
  induction n generalizing pin with
  | zero => cases pin <;> decide +revert
  | succ n ih =>
    obtain ⟨site, rest⟩ := w
    cases site with
    | none => exact (ih pin rest).trans (by omega)
    | some _ => exact Nat.succ_le_succ (ih (!pin) rest)

theorem opposite_decisions (n : ℕ) :
    (∃ w : Wire n, energy n false w = 0) ∧ (∀ w : Wire n, energy n true w ≠ 0) := by
  induction n with
  | zero => exact ⟨⟨(), rfl⟩, fun _ => Nat.one_ne_zero⟩
  | succ n ih =>
    obtain ⟨w, clean⟩ := ih.1
    refine ⟨⟨(none,w), clean⟩, ?_⟩
    rintro ⟨site, rest⟩
    cases site with
    | none => exact ih.2 rest
    | some _ => exact Nat.succ_ne_zero _

def weight (n : ℕ) (pin : Bool) (z : ℚ) := Gibbs.partition (energy n pin) z

theorem weight_succ (n : ℕ) (pin : Bool) (z : ℚ) :
    weight (n+1) pin z = weight n pin z + 2*z*weight n (!pin) z := by
  change (∑ v : Option Bool × Wire n, z ^ energy (n+1) pin v) = _
  rw [Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_bool]
  simp only [energy, pow_succ, ← Finset.sum_mul, weight, Gibbs.partition]
  ring

theorem difference (n : ℕ) (z : ℚ) :
    weight n false z - weight n true z = (1-z)*(1-2*z)^n := by
  induction n with
  | zero => change (∑ _ : Unit, z^0) - (∑ _ : Unit, z^1) = _; simp
  | succ n ih =>
    rw [weight_succ, weight_succ n true]
    simp only [Bool.not_false, Bool.not_true]
    calc
      _ = (1-2*z)*(weight n false z - weight n true z) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

/-- This yes/no pair attains exactly one grid step in `Warm.equal_size_spacing`. -/
theorem attained_spacing (n a : ℕ) :
    weight n false (parameter a) - weight n true (parameter a) =
      ((a:ℚ)+1) / (denominator a : ℚ)^(n+1) := by
  have hd : (denominator a : ℚ) ≠ 0 := by unfold denominator; positivity
  have one : 1 - parameter a = ((a:ℚ)+1) / denominator a := by
    unfold parameter
    field_simp
    simp [denominator]
    ring
  have two : 1-2*parameter a = 1 / (denominator a : ℚ) := by
    unfold parameter
    field_simp
    simp [denominator]
  rw [difference, one, two, one_div_pow, div_mul_div_comm, mul_one, pow_succ, mul_comm (denominator a : ℚ)]

/-- At the limiting fugacity even an exact reading loses all dependence on the parity pin. -/
theorem calibration_blind (n a : ℕ) :
    (1/2:ℚ) - parameter a = 1 / (2 * (denominator a : ℚ)) ∧
      weight (n+1) false (1/2) = weight (n+1) true (1/2) := by
  constructor
  · have hd : (denominator a : ℚ) ≠ 0 := by unfold denominator; positivity
    unfold parameter
    field_simp
    simp [denominator]
  · apply sub_eq_zero.mp
    rw [difference]
    norm_num

/-- An error of half the separation makes a common numerical reading possible.
The observer receives n, a and the scalar reading, with the pin hidden. -/
theorem indistinguishable_reading (n a : ℕ) :
    let radius := ((a:ℚ)+1) / (denominator a : ℚ)^(n+1) / 2
    ∃ y : ℚ, |y-weight n false (parameter a)| ≤ radius ∧
      |y-weight n true (parameter a)| ≤ radius := by
  let u := weight n false (parameter a)
  let v := weight n true (parameter a)
  have gap : u - v = ((a:ℚ)+1) / (denominator a : ℚ)^(n+1) := attained_spacing n a
  have nonneg : 0 ≤ u-v := by rw [gap]; unfold denominator; positivity
  refine ⟨(u+v)/2, ?_, ?_⟩ <;> change |(u+v)/2 - _| ≤ _ <;> apply abs_le.mpr <;> constructor <;> linarith

end PhysicalPnp.WarmParity
