import PhysicalPnp.VerifierReadoutPrecision
import PhysicalPnp.RationalReconstruction
import PhysicalPnp.BinarySATPhysical

/-!
An absolute-error readout of the improving-event probability decides the
native raw input at a known dyadic threshold. Exact rational reconstruction
has its own, larger precision budget and continued-fraction decoder. The
guarantees here take the observed number as input.
-/

namespace PhysicalPnp.VerifierReadoutPrecision

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (State order energy)
open IsingPatchLayout (Spin Rectangle)

private theorem two_halves (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (n : ℕ) :
    2*(1/(2:K)^(n+1)) = 1/(2:K)^n := by rw [pow_succ]; field_simp; ring

private theorem midpoint {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P : Prop} {u y a : K} (miss : ¬P → u=0) (yes : P → 2*a ≤ u) (error : |y-u| < a) : a < y ↔ P := by
  obtain ⟨lo,hi⟩ := abs_lt.mp error
  constructor
  · intro hit
    by_contra no
    have zero := miss no
    linarith only [hi,zero,hit]
  · intro hit
    have present := yes hit
    linarith only [lo,present]

/-- The decision threshold is half the guaranteed positive-event gap. -/
def threshold (F : Formula d) : ℚ := 1/2^(sites F+1)

theorem noisy_threshold (F : Formula d) (y : ℚ) (error : |y-record F| < threshold F) :
    threshold F < y ↔ ∃ x, Better F x := by
  apply midpoint (record_zero F) _ error
  intro hit
  rw [threshold,two_halves]
  exact spin_gap F hit

/-- A closed error budget of a quarter of the yes/no gap also works in the
presence of an exactly-on-grid error report. -/
theorem closed_threshold (F : Formula d) (y : ℚ) (error : |y-record F| ≤ 1/(2:ℚ)^(sites F+2)) :
    threshold F < y ↔ ∃ x, Better F x := by
  apply noisy_threshold F y (error.trans_lt _)
  have scale : 2*(1/(2:ℚ)^(sites F+2)) = threshold F := two_halves ℚ (sites F+1)
  have pos : (0:ℚ) < 1/2^(sites F+2) := by positivity
  linarith only [scale,pos]

/-- If the meter reports signed integer ticks at `S+2` fractional bits, its
entire decision postprocessing is the integer comparison `2 < ticks`. -/
theorem tick_threshold (F : Formula d) (ticks : ℤ)
    (error : |RationalReconstruction.dyadic ticks (sites F+2)-record F| ≤ 1/(2:ℚ)^(sites F+2)) :
    2 < ticks ↔ ∃ x, Better F x := by
  have exact := closed_threshold F _ error
  have mid : threshold F = 2/(2:ℚ)^(sites F+2) :=
    by simpa only [threshold,mul_one_div] using (two_halves ℚ (sites F+1)).symm
  rw [mid,RationalReconstruction.dyadic,Rat.divInt_eq_div] at exact
  push_cast at exact
  rw [div_lt_div_iff_of_pos_right (by positivity)] at exact
  exact_mod_cast exact

theorem integer_threshold (F : Formula d) (y : ℚ) (error : |y-record F| < 1/(2:ℚ)^(bits F+1)) :
    1/(2:ℚ)^(bits F+1) < y ↔ ∃ x, Better F x := by
  apply midpoint (record_zero F) _ error
  intro hit
  rw [two_halves]
  exact integer_gap F hit

theorem real_threshold (F : Formula d) {z : ℝ} (pos : 0 < z) (cold : z ≤ 1) (y : ℝ)
    (error : |y-GibbsPatterns.probability (energy F) z (Better F)| < 1/(2:ℝ)^(sites F+1)) :
    1/(2:ℝ)^(sites F+1) < y ↔ ∃ x, Better F x := by
  apply midpoint _ _ error
  · intro miss
    have empty : GibbsPatterns.mass (energy F) z (Better F) = 0 := by
      classical
      apply Finset.sum_eq_zero
      exact fun x _ => if_neg (fun h => miss ⟨x,h⟩)
    simp [GibbsPatterns.probability,empty]
  · intro hit
    rw [two_halves]
    exact thermal_gap F pos cold hit

theorem interval (F : Formula d) : 0 ≤ record F ∧ record F ≤ 1 := by
  have num : numerator F ≤ denominator F := Finset.sum_le_sum (fun x _ => by
    change (if Better F x then scaled F x else 0) ≤ scaled F x
    split <;> omega)
  have pos : 0 < (denominator F:ℚ) := by exact_mod_cast denominator_pos F
  have castNum : (numerator F:ℚ) ≤ (denominator F:ℚ) := by exact_mod_cast num
  unfold record
  exact ⟨div_nonneg (Nat.cast_nonneg _) pos.le,(div_le_one pos).mpr castNum⟩

/-- Recover the full marginal from a rational observation using the
continued-fraction decoder. Its denominator cap is `2^(bonds+sites)`. -/
theorem reconstruct (F : Formula d) (y : ℚ)
    (error : |y-record F| ≤ 1/(2:ℚ)^(2*(bits F+1)+1)) :
    RationalReconstruction.decode (2^(bits F)) y = some (record F) := by
  apply RationalReconstruction.decode_strict (interval F).1 (interval F).2 (reduced_denominator F)
  rw [abs_sub_comm]
  apply error.trans_lt
  simpa only [RationalReconstruction.gridBits,Nat.log2_two_pow] using
    RationalReconstruction.cell_lt_radius (K := 2^(bits F)) (by positivity)

def area (F : Formula d) := Fintype.card (Rectangle (order F))

theorem sites_area (F : Formula d) : sites F ≤ 2*area F := by
  have injective : Function.Injective (fun s : Spin (order F) => (IsingPatchLayout.place s,IsingPatchLayout.track s)) := by
    intro a b eq
    apply IsingPatchLayout.layout_injective
    exact Prod.ext (Prod.ext (congrArg (fun z : Rectangle (order F) × Bool => z.1.1.val) eq)
      (congrArg (fun z : Rectangle (order F) × Bool => z.1.2.val) eq))
      (congrArg (fun z : Rectangle (order F) × Bool => z.2) eq)
  simpa only [sites,area,Fintype.card_prod,Fintype.card_bool,Nat.mul_comm] using
    Fintype.card_le_of_injective _ injective

theorem bits_area (F : Formula d) : bits F ≤ 4*area F := by
  have site := sites_area F
  have edge : bonds F ≤ 2*area F := IsingTwoTrackVerifier.bond_bound _
  unfold bits
  omega

noncomputable def precisionPolynomial (V : Machine) (w t : Polynomial ℕ) : Polynomial ℕ :=
  180*(27*PlanarVerifierReadout.resourcePolynomial V w t+2)^4

theorem polynomial_bits (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    bits F ≤ (precisionPolynomial V w t).eval x.length := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  have lo := bits_area F
  have hi := IsingTwoTrackVerifier.verifier_area V w t x
  change area F ≤ _ at hi
  simp only [precisionPolynomial,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_ofNat]
  change bits F ≤ 180*(27*(PlanarVerifierReadout.resourcePolynomial V w t).eval x.length+2)^4
  omega

theorem raw_widths (V : Machine) (w t : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    let b := (precisionPolynomial V w t).eval x.length
    sites F+2 ≤ b+2 ∧ 2*(bits F+1)+1 ≤ 2*(b+1)+1 := by
  dsimp only
  have h := polynomial_bits V w t x
  dsimp only at h
  unfold bits at h ⊢
  omega

/-- Native word input, raw verifier and clocks. The implemented readout
computes the ratio by finite summation before testing the dyadic threshold. -/
def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  decide (threshold F < record F)

theorem exact_cut (F : Formula d) : threshold F < record F ↔ ∃ mask, IsingImprovement.weight F mask < 0 := by
  have pos : 0 < threshold F := by unfold threshold; positivity
  exact (noisy_threshold F (record F) (by simpa using pos)).trans
    (SignedCut.improves_iff (IsingImprovement.graph F) (IsingImprovement.reference F)).symm

theorem same_language (V : Machine) (w t : Polynomial ℕ) : language V w t = IsingImprovement.language V w t := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [language,IsingImprovement.language,decide_eq_true_eq]
  exact exact_cut (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length))

theorem p_equals_np_iff_readout : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simpa only [same_language] using IsingImprovement.p_equals_np_iff_improvement

/-- This fixed physical compiler accepts exactly the sparse binary SAT
encoding, including its convention for malformed inputs. -/
theorem binary_sat (x : Word) : threshold (BinarySATPhysical.formula x) < record (BinarySATPhysical.formula x) ↔
    HistoryCNF.binarySATLanguage x = true := (exact_cut _).trans (BinarySATPhysical.cuts_iff x)

end PhysicalPnp.VerifierReadoutPrecision
