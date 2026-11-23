import PhysicalPnp.VerifierReadoutDecision

/-! A strictly positive partition sum with a constant relative decision gap.
Each original signed bond is repeated on the same two physical spins.
The bond count and local multiplicity are part of the construction. -/

namespace PhysicalPnp.ReplicatedBath

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State energy floor)
open VerifierReadoutPrecision (sites bonds)

def parallel (G : SignedCut.Network V J) (m : ℕ) : SignedCut.Network V (J × Fin m) where
  left e := G.left e.1
  right e := G.right e.1
  negative e := G.negative e.1

theorem parallel_energy [Fintype J] (G : SignedCut.Network V J) (m : ℕ) (s : V → Bool) :
    SignedCut.energy (parallel G m) s = m * SignedCut.energy G s := by
  simp [SignedCut.energy, SignedCut.cost, parallel, Fintype.sum_prod_type, Finset.mul_sum]

def copies (F : Formula d) := 2 * (sites F + 3)

abbrev z : ℚ := 3 / 4

/-- Ordinary unnormalized weight summed over every spin assignment. -/
def total (F : Formula d) :=
  Gibbs.partition (SignedCut.energy (parallel (IsingImprovement.graph F) (copies F))) z

/-- A known positive calibration set by the public energy floor. -/
def scale (F : Formula d) := z ^ (copies F * floor F)

def relativeTotal (F : Formula d) :=
  Gibbs.partition (fun s : State F => copies F * (energy F s - floor F)) z

theorem total_pos (F : Formula d) : 0 < total F := Gibbs.partition_pos _ (by norm_num)

theorem scale_pos (F : Formula d) : 0 < scale F := pow_pos (by norm_num) _

theorem normalized (F : Formula d) : total F = scale F * relativeTotal F := by
  simp only [total, relativeTotal, scale, Gibbs.partition, Finset.mul_sum, parallel_energy]
  apply Finset.sum_congr rfl
  intro s _
  change z^(copies F * energy F s) = _ * _
  rw [← pow_add, ← Nat.mul_add, Nat.add_sub_of_le (IsingSoftWitnessPins.floor_le F s)]

theorem yes_mass (F : Formula d) (yes : Nonempty (ParsimoniousCNF.Models F)) :
    1 ≤ relativeTotal F := by
  obtain ⟨a⟩ := yes
  exact Gibbs.partition_ge_one_of_zero (by norm_num) ⟨IsingImprovement.modelState F a, by
    simp [IsingImprovement.model_energy]⟩

private theorem no_cost (F : Formula d) (no : ¬Nonempty (ParsimoniousCNF.Models F)) (s : State F) :
    floor F + 2 ≤ energy F s := by
  rw [← IsingImprovement.reference_energy]
  exact le_of_not_gt fun lt => no ⟨IsingImprovement.modelOfImprovement F s lt⟩

private theorem suppressed (n : ℕ) : (2 : ℚ)^n * z^(4 * (n+3)) ≤ 1/27 := by
  rw [pow_mul]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ z^4)
    (by norm_num : z^4 ≤ (1/3 : ℚ)) (n+3)
  calc
    _ ≤ (2 : ℚ)^n * (1/3 : ℚ)^(n+3) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (2/3 : ℚ)^n * (1/27) := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
    _ ≤ _ := mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))

theorem no_mass (F : Formula d) (no : ¬Nonempty (ParsimoniousCNF.Models F)) :
    relativeTotal F ≤ 1/27 := by
  have point (s : State F) : z^(copies F * (energy F s - floor F)) ≤ z^(4 * (sites F+3)) := by
    have gap : 2 ≤ energy F s - floor F := by have := no_cost F no s; omega
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    calc
      4*(sites F+3) = copies F * 2 := by unfold copies; ring
      _ ≤ _ := Nat.mul_le_mul_left _ gap
  calc
    relativeTotal F ≤ ∑ _s : State F, z^(4*(sites F+3)) := Finset.sum_le_sum (fun s _ => point s)
    _ = (2 : ℚ)^(sites F) * z^(4*(sites F+3)) := by
      simp [sites, IsingTwoTrackVerifier.State, IsingPatchLayout.State, Fintype.card_fun]
    _ ≤ _ := suppressed _

/-- The permitted error is relative to the unshifted, strictly positive sum. -/
theorem read_total (F : Formula d) (meter : ℚ) (lo : total F / 2 ≤ meter)
    (hi : meter ≤ 2 * total F) : 3 * scale F / 8 < meter ↔ Nonempty (ParsimoniousCNF.Models F) := by
  have pos := scale_pos F
  rw [normalized] at lo hi
  constructor
  · intro reading
    by_contra no
    have bound := mul_le_mul_of_nonneg_left (no_mass F no) pos.le
    linarith
  · intro yes
    have bound := mul_le_mul_of_nonneg_left (yes_mass F yes) pos.le
    linarith

/-- Simultaneous factor-two uncertainty in the measured sum and the common
positive calibration still leaves a gap between the possible ratios. -/
theorem read_pair (F : Formula d) (meter calibration : ℚ) (lo : total F / 2 ≤ meter)
    (hi : meter ≤ 2*total F) (baseLo : scale F / 2 ≤ calibration)
    (baseHi : calibration ≤ 2*scale F) : calibration / 5 < meter ↔ Nonempty (ParsimoniousCNF.Models F) := by
  have pos := scale_pos F
  rw [normalized] at lo hi
  constructor
  · intro high
    by_contra no
    have bound := mul_le_mul_of_nonneg_left (no_mass F no) pos.le
    linarith only [baseLo, hi, high, bound, pos]
  · intro yes
    have bound := mul_le_mul_of_nonneg_left (yes_mass F yes) pos.le
    linarith only [baseHi, lo, bound, pos]

theorem effective_fugacity (F : Formula d) :
    total F = Gibbs.partition (energy F) (z^(copies F)) := by
  simp only [total, Gibbs.partition, parallel_energy, ← pow_mul]
  rfl

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  decide (3 * scale F / 8 < total F)

theorem same_language (V : Machine) (w t : Polynomial ℕ) :
    language V w t = IsingImprovement.language V w t := by
  funext x
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  change decide (3*scale F/8 < total F) = decide (∃ mask, IsingImprovement.weight F mask < 0)
  apply decide_eq_decide.mpr
  have pos := total_pos F
  have lo : total F / 2 ≤ total F := by linarith only [pos]
  have hi : total F ≤ 2 * total F := by linarith only [pos]
  exact (read_total F (total F) lo hi).trans (IsingImprovement.cuts_iff F).symm

theorem p_equals_np_iff_positive_threshold : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x, Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_language, IsingImprovement.p_equals_np_iff_improvement]

/-- The number of physical bond records with multiplicity. -/
theorem hardware (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    let P := VerifierReadoutPrecision.precisionPolynomial V w t
    bonds F * copies F ≤ (P * (2 * (P + 3))).eval x.length := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  let P := VerifierReadoutPrecision.precisionPolynomial V w t
  have h := VerifierReadoutPrecision.polynomial_bits V w t x
  change bonds F + sites F ≤ P.eval x.length at h
  change bonds F * copies F ≤ (P * (2 * (P + 3))).eval x.length
  simp only [copies, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left 2 (by omega))

end PhysicalPnp.ReplicatedBath
