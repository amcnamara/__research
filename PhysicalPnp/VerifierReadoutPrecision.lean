import PhysicalPnp.VerifierThermalDefects
import PhysicalPnp.ReferencePrecision

/-!
The probability that a single equilibrium state beats the known reference
has an executable integer-ratio expression at fugacity one half. Its reduced
denominator and the precision for deciding positivity obey different bounds.
The latter only uses that every nonempty improving event contains a ground
state. The computations defining the ratio enumerate all spin assignments.
-/

namespace PhysicalPnp.VerifierReadoutPrecision

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State order energy floor)
open IsingImprovement (reference)
open IsingPatchLayout (Spin Bond Rectangle)

abbrev Better (F : Formula d) (x : State F) := energy F x < energy F (reference F)

def sites (F : Formula d) := Fintype.card (Spin (order F))
def bonds (F : Formula d) := Fintype.card (Bond (order F))
def bits (F : Formula d) := bonds F + sites F

def scaled (F : Formula d) (x : State F) : ℕ := 2^(bonds F - energy F x)
def numerator (F : Formula d) : ℕ := ∑ x, if Better F x then scaled F x else 0
def denominator (F : Formula d) : ℕ := ∑ x, scaled F x
def record (F : Formula d) : ℚ := (numerator F : ℚ)/(denominator F : ℚ)

theorem energy_le (F : Formula d) (x : State F) : energy F x ≤ bonds F := by
  let neg := IsingListPatch.cableSign (IsingTwoTrackVerifier.source F)
  change (∑ e, IsingSignedPatch.bondCost neg x e) ≤ _
  calc
    _ ≤ ∑ _e : Bond (order F), 1 := Finset.sum_le_sum (fun e _ => IsingSignedPatch.unit_cost neg x e)
    _ = _ := by simp [bonds]

theorem scaled_positive (F : Formula d) (x : State F) : 0 < scaled F x := by unfold scaled; positivity

theorem scaled_weight (F : Formula d) (x : State F) :
    (scaled F x : ℝ) = (2:ℝ)^(bonds F) * (1/2:ℝ)^(energy F x) := by
  simp only [scaled,Nat.cast_pow,Nat.cast_ofNat,one_div_pow,mul_one_div]
  apply (eq_div_iff (by positivity)).mpr
  rw [← pow_add, Nat.sub_add_cancel (energy_le F x)]

theorem denominator_pos (F : Formula d) : 0 < denominator F :=
  Finset.sum_pos (fun x _ => scaled_positive F x) Finset.univ_nonempty

theorem denominator_bound (F : Formula d) : denominator F ≤ 2^(bits F) := by
  calc
    _ ≤ ∑ _x : State F, 2^(bonds F) := Finset.sum_le_sum (fun _ _ =>
      Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ = _ := by simp [bits,sites,IsingTwoTrackVerifier.State,IsingPatchLayout.State,Fintype.card_fun,
      pow_add,Nat.mul_comm]

theorem reduced_denominator (F : Formula d) : (record F).den ≤ 2^(bits F) := by
  have eq : record F = Rat.divInt (numerator F) (denominator F) := by rw [Rat.divInt_eq_div]; rfl
  rw [eq]
  have divides : (Rat.divInt (numerator F) (denominator F)).den ∣ denominator F :=
    Int.natCast_dvd_natCast.mp (Rat.den_dvd _ _)
  exact (Nat.le_of_dvd (denominator_pos F) divides).trans (denominator_bound F)

private theorem scaled_event (F : Formula d) : (numerator F : ℝ) =
    (2:ℝ)^(bonds F) * GibbsPatterns.mass (energy F) (1/2:ℝ) (Better F) := by
  classical
  simp only [numerator, GibbsPatterns.mass, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases yes : Better F x <;> simp [yes,scaled_weight]

private theorem scaled_total (F : Formula d) : (denominator F : ℝ) =
    (2:ℝ)^(bonds F) * GibbsPatterns.mass (energy F) (1/2:ℝ) (fun _ => True) := by
  simp only [denominator,Nat.cast_sum,GibbsPatterns.mass,if_true,Finset.mul_sum,scaled_weight]

theorem record_eq_probability (F : Formula d) :
    (record F : ℝ) = GibbsPatterns.probability (energy F) (1/2:ℝ) (Better F) := by
  simp only [record,Rat.cast_div,Rat.cast_natCast,scaled_event,scaled_total,GibbsPatterns.probability]
  exact mul_div_mul_left _ _ (by positivity)

theorem numerator_positive (F : Formula d) : 0 < numerator F ↔ ∃ x, Better F x := by
  constructor
  · intro pos
    by_contra! miss
    have zero : numerator F = 0 := by
      unfold numerator
      exact Finset.sum_eq_zero (fun x _ => if_neg (miss x))
    omega
  · rintro ⟨x,good⟩
    have single : (if Better F x then scaled F x else 0) ≤ numerator F :=
      Finset.single_le_sum (s := Finset.univ) (f := fun y => if Better F y then scaled F y else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    rw [if_pos good] at single
    exact (scaled_positive F x).trans_le single

theorem record_zero (F : Formula d) (miss : ¬∃ x, Better F x) : record F = 0 := by
  have num := Nat.eq_zero_of_not_pos (mt (numerator_positive F).mp miss)
  simp [record,num]

theorem integer_gap (F : Formula d) (yes : ∃ x, Better F x) : (1:ℚ)/2^(bits F) ≤ record F := by
  have pos : 0 < (denominator F:ℚ) := by exact_mod_cast denominator_pos F
  apply (div_le_div_iff₀ (by positivity) pos).mpr
  have n : 1 ≤ numerator F := (numerator_positive F).mpr yes
  have bound : denominator F ≤ numerator F*2^(bits F) := (denominator_bound F).trans
    (by simpa only [one_mul] using Nat.mul_le_mul_right (2^(bits F)) n)
  simpa only [one_mul] using (show (denominator F:ℚ) ≤ (numerator F:ℚ)*2^(bits F) by exact_mod_cast bound)

/-- Any event containing a minimum-energy configuration receives at least
the reciprocal of the state count when weights decrease with energy. -/
theorem minimum_event {V : Type*} [Fintype V] [DecidableEq V] (e : (V → Bool) → ℕ) (event : (V → Bool) → Prop)
    (x : V → Bool) (marked : event x) (least : ∀ y, e x ≤ e y) {z : ℝ} (pos : 0 < z) (cold : z ≤ 1) :
    (1:ℝ)/2^(Fintype.card V) ≤ GibbsPatterns.probability e z event := by
  classical
  have singleton : GibbsPatterns.mass e z (fun y => y = x) = z^(e x) := calc
    _ = ∑ y : V → Bool, if y = x then z^(e x) else 0 := by
      unfold GibbsPatterns.mass
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : y = x <;> simp [h]
    _ = _ := by simp
  have peak : z^(e x) ≤ GibbsPatterns.mass e z event :=
    singleton ▸ GibbsPatterns.mass_mono e pos.le (fun _ same => same.symm ▸ marked)
  have total : GibbsPatterns.mass e z (fun _ => True) ≤ (2:ℝ)^(Fintype.card V)*z^(e x) := by
    simp only [GibbsPatterns.mass,if_true]
    calc
      _ ≤ ∑ _y : V → Bool, z^(e x) := Finset.sum_le_sum (fun y _ => pow_le_pow_of_le_one pos.le cold (least y))
      _ = _ := by simp [Fintype.card_fun]
  apply (div_le_div_iff₀ (by positivity) (GibbsPatterns.total_pos e pos)).mpr
  rw [one_mul,mul_comm (GibbsPatterns.mass _ _ _)]
  exact total.trans (mul_le_mul_of_nonneg_left peak (by positivity))

/-- A model supplies a ground state within the marked event. -/
theorem thermal_gap (F : Formula d) {z : ℝ} (pos : 0 < z) (cold : z ≤ 1) (yes : ∃ x, Better F x) :
    (1:ℝ)/2^(sites F) ≤ GibbsPatterns.probability (energy F) z (Better F) := by
  obtain ⟨a⟩ := (IsingImprovement.improvement_iff_model F).mp yes
  apply minimum_event (energy F) (Better F) (IsingImprovement.modelState F a)
    (IsingImprovement.model_better F a) _ pos cold
  intro y
  rw [IsingImprovement.model_energy]
  exact IsingSoftWitnessPins.floor_le F y

theorem spin_gap (F : Formula d) (yes : ∃ x, Better F x) : (1:ℚ)/2^(sites F) ≤ record F := by
  have h := thermal_gap F (z := 1/2) (by norm_num) (by norm_num) yes
  rw [← record_eq_probability] at h
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  exact h

end PhysicalPnp.VerifierReadoutPrecision
