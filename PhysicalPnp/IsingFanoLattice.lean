import PhysicalPnp.IsingFanoBonds
import PhysicalPnp.IsingSignedPatch

/-! The 28 Fano readings on an ordinary finite square lattice. Copying a reading
along its patch and its cables preserves the full correlation table. A fixed
representative of every reading allows arbitrary physical laws to be restricted. -/

namespace PhysicalPnp.IsingFanoLattice

open IsingFano (Reading gram)
open IsingFanoCharges (number)
open IsingParityWitness (moment)

abbrev Spin := IsingPatchLayout.Spin 28
abbrev State := IsingPatchLayout.State 28
abbrev Bond := IsingPatchLayout.Bond 28

def label (u : Spin) : Reading := number.symm (IsingSpatialWitness.label u)

def representative (i : Reading) : Spin := .inl (number i, 0, 0)

@[simp] theorem label_representative (i : Reading) : label (representative i) = i :=
  number.symm_apply_apply i

theorem representative_injective : Function.Injective representative :=
  (show Function.LeftInverse label representative from label_representative).injective

/-- Visibility changes the correlations between logical readings. Two sites
carrying the same label have correlation one for every visibility. -/
noncomputable def matrix (v : ℝ) (u w : Spin) : ℝ :=
  IsingFanoVisibility.table v (label u) (label w)

theorem full_gram (u w : Spin) : matrix 1 u w = (gram (label u) (label w) : ℝ) :=
  IsingFanoVisibility.full_table _ _

theorem diagonal (v : ℝ) (u : Spin) : matrix v u u = 1 := by
  simp [matrix, IsingFanoVisibility.table]

theorem symmetric (u w : Spin) : matrix 1 u w = matrix 1 w u := by
  simpa only [full_gram] using congrArg (fun q : ℚ => (q : ℝ)) (IsingFano.symmetric (label u) (label w))

/-- Group arbitrary coefficients on physical spins by their common Fano reading. -/
def groupCharge {R : Type*} [AddCommMonoid R] (c : Spin → R) (i : Reading) : R :=
  ∑ u, if label u = i then c u else 0

theorem group_total {R : Type*} [AddCommMonoid R] (c : Spin → R) :
    ∑ i, groupCharge c i = ∑ u, c u := by
  unfold groupCharge
  rw [Finset.sum_comm]
  simp

private theorem group_mul (c : Spin → ℝ) (f : Reading → ℝ) :
    ∑ i, groupCharge c i * f i = ∑ u, c u * f (label u) := by
  simp only [groupCharge, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem quadratic_pull (c : Spin → ℝ) (M : Reading → Reading → ℝ) :
    (∑ u, ∑ w, c u * M (label u) (label w) * c w) =
      ∑ i, ∑ j, groupCharge c i * M i j * groupCharge c j := by
  have right (f : Reading → ℝ) :
      ∑ i, f i * groupCharge c i = ∑ u, f (label u) * c u := by
    simpa only [mul_comm] using group_mul c f
  have row (i : Reading) : (∑ j, groupCharge c i * M i j * groupCharge c j) =
      groupCharge c i * ∑ w, M i (label w) * c w := by
    rw [← right (M i), Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [row]
  rw [group_mul]
  simp only [Finset.mul_sum, mul_assoc]

theorem psd (c : Spin → ℝ) : 0 ≤ ∑ u, ∑ w, c u * matrix 1 u w * c w := by
  simp only [full_gram]
  rw [quadratic_pull c (fun i j => (gram i j : ℝ))]
  exact IsingFanoCharges.psd _

private theorem group_cast (c : Spin → ℤ) (i : Reading) :
    ((groupCharge c i : ℤ) : ℝ) = groupCharge (fun u => (c u : ℝ)) i := by
  simp [groupCharge, apply_ite (fun z : ℤ => (z : ℝ))]

theorem form_pull (v : ℝ) (c : Spin → ℤ) :
    IsingParityWitness.form c (matrix v) =
      IsingParityWitness.form (groupCharge c) (IsingFanoVisibility.table v) := by
  simp only [IsingParityWitness.form, matrix, group_cast]
  apply quadratic_pull

theorem all_odd {v : ℝ} (lo : 0 ≤ v) (hi : v ≤ 1) (c : Spin → ℤ)
    (odd : Odd (∑ u, c u)) : 1 ≤ IsingParityWitness.form c (matrix v) := by
  rw [form_pull]
  apply IsingFanoVisibility.all_odd lo hi
  simpa only [group_total] using odd

def restrict {S : Type*} (a : S → State) (s : S) (i : Reading) := a s (representative i)

def copy {S : Type*} (a : S → Reading → Bool) (s : S) (u : Spin) := a s (label u)

theorem restrict_moment {S : Type*} [Fintype S] (p : S → ℝ) (a : S → State) (i j : Reading) :
    moment p (restrict a) i j = moment p a (representative i) (representative j) := rfl

theorem copy_moment {S : Type*} [Fintype S] (p : S → ℝ) (a : S → Reading → Bool) (u w : Spin) :
    moment p (copy a) u w = moment p a (label u) (label w) := rfl

/-- The threshold quantifies over arbitrary finite hidden variables and
arbitrary joint configurations of all physical spins. -/
theorem realizable_iff {v : ℝ} (lo : 0 ≤ v) :
    (∃ (n : ℕ) (p : Fin n → ℝ) (a : Fin n → State),
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧ moment p a = matrix v) ↔ v ≤ 6/7 := by
  constructor
  · rintro ⟨n, p, a, pos, norm, eq⟩
    apply IsingFanoVisibility.visibility_bound p (restrict a) pos norm
    funext i j
    rw [restrict_moment, eq]
    simp [matrix]
  · intro hi
    obtain ⟨n, p, a, pos, norm, eq⟩ := (IsingFanoVisibility.realizable_iff lo).2 hi
    refine ⟨n, p, copy a, pos, norm, ?_⟩
    funext u w
    rw [copy_moment, eq, matrix]

theorem accuracy_floor {S : Type*} [Fintype S] (p : S → ℝ) (a : S → State)
    (pos : ∀ s, 0 ≤ p s) (norm : ∑ s, p s = 1) (ε : ℝ)
    (error : ∀ u w, u ≠ w → |moment p a u w - matrix 1 u w| ≤ ε) : 1/21 ≤ ε := by
  apply IsingFanoVisibility.accuracy_floor p (restrict a) pos norm
  intro i j ne
  simpa only [restrict_moment, matrix, label_representative] using
    error (representative i) (representative j) (representative_injective.ne ne)

/-- A single physical law attains the minimax precision. Repeated logical
labels agree exactly, including repetitions at different physical sites. -/
theorem accuracy_attained (u w : Spin) :
    |moment (IsingFanoVisibility.mass (6/7)) (copy IsingFanoVisibility.obs) u w - matrix 1 u w| =
      if label u = label w then 0 else 1/21 := by
  rw [copy_moment]
  unfold matrix
  by_cases eq : label u = label w
  · simp [eq, IsingParityWitness.moment_diag _ _ (IsingFanoVisibility.normalized _),
      IsingFanoVisibility.table]
  · simpa only [if_neg eq] using IsingFanoVisibility.accuracy_attained _ _ eq

noncomputable def agreement {S : Type*} [Fintype S] (p : S → ℝ) (a : S → State) (u w : Spin) :=
  ∑ s, if a s u = a s w then p s else 0

theorem agreement_witness {S : Type*} [Fintype S] (p : S → ℝ) (a : S → State)
    (pos : ∀ s, 0 ≤ p s) (norm : ∑ s, p s = 1) :
    ∃ u w, u ≠ w ∧ 1/42 ≤ |agreement p a u w - (1 + matrix 1 u w)/2| := by
  obtain ⟨i, j, ne, h⟩ := IsingFanoVisibility.agreement_witness p (restrict a) pos norm
  refine ⟨representative i, representative j, representative_injective.ne ne, ?_⟩
  simpa only [agreement, IsingFanoVisibility.agree, restrict, matrix, label_representative] using h

theorem agreement_attained (u w : Spin) :
    |agreement (IsingFanoVisibility.mass (6/7)) (copy IsingFanoVisibility.obs) u w -
      (1 + matrix 1 u w)/2| = if label u = label w then 0 else 1/42 := by
  by_cases eq : label u = label w
  · have same : agreement (IsingFanoVisibility.mass (6/7)) (copy IsingFanoVisibility.obs) u w = 1 := by
      simpa only [agreement, copy, eq, if_pos rfl] using IsingFanoVisibility.normalized (6/7)
    have entry : matrix 1 u w = 1 := by simp [matrix, IsingFanoVisibility.table, eq]
    rw [same, entry, if_pos eq]
    norm_num
  · simpa only [agreement, copy, matrix, IsingFanoVisibility.agree, if_neg eq] using
      IsingFanoVisibility.agreement_attained _ _ eq

/-- Each of the four geometric cables for a pair has the same preferred parity. -/
def negative (e : IsingPatchNetwork.Cable 28) := IsingFanoBonds.negative e.1

def energy (x : State) := IsingSignedPatch.physicalEnergy negative x

def ground : State := IsingSignedPatch.lift IsingFanoBonds.ground

theorem logical_energy (x : Fin 28 → Bool) :
    IsingSignedPatch.logicalEnergy negative x = 4 * IsingFanoBonds.energy x := by
  unfold IsingSignedPatch.logicalEnergy IsingFanoBonds.energy
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp [negative, IsingSignedPatch.edgeCost, IsingFanoBonds.cost]

theorem minimum (x : State) : 540 ≤ energy x := by
  have bound := IsingSignedPatch.rounded_le negative x
  rw [logical_energy] at bound
  exact (Nat.mul_le_mul_left 4 (IsingFanoBonds.minimum _)).trans bound

theorem ground_attained : energy ground = 540 := by
  rw [energy, ground, IsingSignedPatch.lift_energy, logical_energy, IsingFanoBonds.ground_attained]

theorem rounded_ground (i : Reading) : energy (copy IsingFanoVisibility.rounded i) = 540 := by
  change energy (IsingSignedPatch.lift (IsingFanoBonds.roundedState i)) = _
  rw [energy, IsingSignedPatch.lift_energy, logical_energy, IsingFanoBonds.every_rounded]

private theorem mean_sign (q : Bool) (r : ℝ) : IsingSignedPatch.meanCost q r =
    (1 - (QuadraticPhase.sign q : ℝ) * r)/2 := by
  cases q <;> simp [IsingSignedPatch.meanCost, QuadraticPhase.sign]

/-- Predicted total energy as a sum on the actual unit bonds. -/
noncomputable def prediction (v : ℝ) := IsingSignedPatch.tablePredicted negative (matrix v)

theorem prediction_visible (v : ℝ) : prediction v = 756 - 252*v := by
  change IsingSignedPatch.physicalPredicted negative (IsingFanoBonds.matrix v) = _
  rw [IsingSignedPatch.predicted_eq _ _ (IsingFanoBonds.matrix_diag v)]
  have four : IsingSignedPatch.logicalPredicted negative (IsingFanoBonds.matrix v) =
      4 * IsingFanoBonds.prediction (IsingFanoBonds.matrix v) := by
    unfold IsingSignedPatch.logicalPredicted IsingFanoBonds.prediction
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    simp [negative, mean_sign, IsingFanoBonds.bondPrediction]
  rw [four, IsingFanoBonds.prediction_visible]
  ring

theorem prediction_full : prediction 1 = 504 := by rw [prediction_visible]; norm_num

theorem expected_floor {S : Type*} [Fintype S] (p : S → ℝ) (a : S → State)
    (pos : ∀ s, 0 ≤ p s) (norm : ∑ s, p s = 1) : 540 ≤ ∑ s, p s * (energy (a s) : ℝ) := by
  calc
    (540 : ℝ) = (∑ s, p s) * 540 := by rw [norm, one_mul]
    _ = ∑ s, p s * 540 := Finset.sum_mul ..
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (by exact_mod_cast minimum (a s)) (pos s)

theorem mean_energy {S : Type*} [Fintype S] (p : S → ℝ) (a : S → State) (norm : ∑ s, p s = 1) :
    IsingSignedPatch.tablePredicted negative (moment p a) = ∑ s, p s * (energy (a s) : ℝ) := by
  have bond (e : Bond) : IsingSignedPatch.meanCost (IsingSignedPatch.negative negative e)
      (moment p a (IsingPatchLayout.ends e).1 (IsingPatchLayout.ends e).2) =
      ∑ s, p s * (IsingSignedPatch.bondCost negative (a s) e : ℝ) := by
    let q := IsingSignedPatch.negative negative e
    let u := (IsingPatchLayout.ends e).1
    let w := (IsingPatchLayout.ends e).2
    have term (s : S) : p s * (IsingSignedPatch.bondCost negative (a s) e : ℝ) =
        (p s - (QuadraticPhase.sign q : ℝ) *
          (p s * (QuadraticPhase.sign (a s u) : ℝ) * (QuadraticPhase.sign (a s w) : ℝ)))/2 := by
      change p s * (IsingFanoBonds.cost q (a s u) (a s w) : ℝ) = _
      rw [IsingFanoBonds.cost_sign]
      ring
    rw [mean_sign]
    simp only [term, ← Finset.sum_div, Finset.sum_sub_distrib, norm, ← Finset.mul_sum]
    rfl
  unfold IsingSignedPatch.tablePredicted
  simp_rw [bond]
  rw [Finset.sum_comm]
  simp only [energy, IsingSignedPatch.physicalEnergy, Nat.cast_sum, Finset.mul_sum]

/-- This precision bound uses only nearest-neighbor measurements.
It charges a possible error at every bond. -/
theorem bond_tolerance {S : Type*} [Fintype S] (p : S → ℝ) (a : S → State)
    (pos : ∀ s, 0 ≤ p s) (norm : ∑ s, p s = 1) (ε : ℝ)
    (error : ∀ e : Bond,
      IsingSignedPatch.meanCost (IsingSignedPatch.negative negative e)
        (moment p a (IsingPatchLayout.ends e).1 (IsingPatchLayout.ends e).2) -
      IsingSignedPatch.meanCost (IsingSignedPatch.negative negative e)
        (matrix 1 (IsingPatchLayout.ends e).1 (IsingPatchLayout.ends e).2) ≤ ε) :
    36 ≤ (Fintype.card Bond : ℝ) * ε := by
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun e _ => error e)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at upper
  change IsingSignedPatch.tablePredicted negative (moment p a) - prediction 1 ≤ _ at upper
  rw [mean_energy p a norm, prediction_full] at upper
  linarith only [upper, expected_floor p a pos norm]

/-- The visibility threshold already follows by measuring correlations on the
unit bonds. The target assigns perfect agreement to every wire that copies a label. -/
theorem bond_realizable_iff {v : ℝ} (lo : 0 ≤ v) :
    (∃ (n : ℕ) (p : Fin n → ℝ) (a : Fin n → State),
      (∀ s, 0 ≤ p s) ∧ (∑ s, p s = 1) ∧ ∀ e : Bond,
        moment p a (IsingPatchLayout.ends e).1 (IsingPatchLayout.ends e).2 =
        matrix v (IsingPatchLayout.ends e).1 (IsingPatchLayout.ends e).2) ↔ v ≤ 6/7 := by
  constructor
  · rintro ⟨n, p, a, pos, norm, eq⟩
    have same : IsingSignedPatch.tablePredicted negative (moment p a) = prediction v := by
      unfold prediction IsingSignedPatch.tablePredicted
      apply Finset.sum_congr rfl
      intro e _
      rw [eq e]
    have h := expected_floor p a pos norm
    rw [← mean_energy p a norm, same, prediction_visible] at h
    linarith
  · intro hi
    obtain ⟨n, p, a, pos, norm, eq⟩ := (realizable_iff lo).2 hi
    exact ⟨n, p, a, pos, norm, fun _ => by rw [eq]⟩

theorem site_caps (z : IsingPatchLayout.Point) :
    (Finset.univ.filter (fun s : Spin => IsingPatchLayout.position s = z)).card ≤ 2 ∧
      (IsingPatchLayout.siteBonds 28 z).card ≤ 4 :=
  ⟨IsingPatchLayout.site_capacity z, IsingPatchLayout.site_degree 28 z⟩

theorem rectangle_area : Fintype.card (IsingPatchLayout.Rectangle 28) = 10279836 := by
  rw [IsingPatchLayout.area]
  decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2400000 in
/-- Count the finite cable lengths before evaluating the cardinalities. -/
private theorem internal_spins :
    (∑ e : IsingPatchNetwork.Cable 28, IsingPatchLayout.len e) = 4756248 := by decide +kernel

theorem spin_count : Fintype.card Spin = 5113780 := by
  simp only [Spin, IsingPatchLayout.Spin, IsingPatchLayout.Store, IsingPatchLayout.Side,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, internal_spins]
  decide

theorem bond_count : Fintype.card Bond = 5466496 := by
  have cables : Fintype.card (IsingPatchNetwork.Cable 28) = 1512 := by
    rw [Fintype.card_prod, IsingFanoBonds.bond_count, Fintype.card_fin]
  simp only [Bond, IsingPatchLayout.Bond, IsingPatchLayout.Horizontal, IsingPatchLayout.Vertical,
    IsingPatchLayout.CableBond, IsingPatchLayout.Side, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_sigma, Fintype.card_fin, Finset.sum_add_distrib, internal_spins, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, mul_one, cables]
  decide

theorem unit_bond (x : State) (e : Bond) :
    IsingSignedPatch.bondCost negative x e ≤ 1 ∧
    Nat.dist (IsingPatchLayout.position (IsingPatchLayout.ends e).1).1
      (IsingPatchLayout.position (IsingPatchLayout.ends e).2).1 +
    Nat.dist (IsingPatchLayout.position (IsingPatchLayout.ends e).1).2
      (IsingPatchLayout.position (IsingPatchLayout.ends e).2).2 = 1 :=
  ⟨IsingSignedPatch.unit_cost _ _ _, IsingPatchLayout.unit_distance e⟩

theorem regional_entropy (R : Finset AreaSimulation.Point) {planck faceArea : ℝ}
    (hp : 0 < planck) (scale : 4*planck*Real.log 2 ≤ faceArea) :
    Real.log (RectangleRecords.observations (@IsingPatchLayout.place 28) IsingPatchLayout.track R).card ≤
      (AreaSimulation.boundary R).card * faceArea / (4*planck) :=
  IsingSpatialWitness.regional_entropy _ _ hp scale

end PhysicalPnp.IsingFanoLattice
