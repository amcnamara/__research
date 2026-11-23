import PhysicalPnp.Precision
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Joint readout of independent copies of a clean, amplitude-encoded qubit. -/

namespace PhysicalPnp.QuantumReadout

open scoped BigOperators InnerProductSpace
open PhysicalPnp.Precision

noncomputable section

abbrev Register (t : ℕ) := EuclideanSpace ℂ (Fin t → Bool)

private def amplitude (p : ℝ) (b : Bool) := if b then Real.sqrt p else Real.sqrt (1 - p)

/-- Computational-basis coefficients of the t-fold tensor power of the qubit
with amplitudes sqrt(1-p) and sqrt(p). The source supplies clean, independent copies. -/
def copies (p : ℝ) (t : ℕ) : Register t :=
  (WithLp.equiv 2 _).symm (fun bits => ((∏ i, amplitude p (bits i) : ℝ) : ℂ))

/-- The all-zero ket. -/
def reference (t : ℕ) : Register t := EuclideanSpace.single (fun _ => false) 1

private theorem amplitude_nonneg (p : ℝ) (b : Bool) : 0 ≤ amplitude p b := by
  cases b <;> exact Real.sqrt_nonneg _

theorem copies_normalized {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (t : ℕ) :
    ‖copies p t‖ = 1 := by
  have hentry (bits : Fin t → Bool) :
      ‖copies p t bits‖ ^ 2 = ∏ i, amplitude p (bits i) ^ 2 := by
    change ‖((∏ i, amplitude p (bits i) : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_of_nonneg (Finset.prod_nonneg (fun _ _ => amplitude_nonneg _ _)),
      Finset.prod_pow]
  have hsum : ∑ b : Bool, amplitude p b ^ 2 = 1 := by
    simp [Fintype.sum_bool, amplitude, Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]
  have hnorm : ‖copies p t‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp_rw [hentry]
    rw [← Fintype.prod_sum (fun (_ : Fin t) (b : Bool) => amplitude p b ^ 2)]
    simp only [hsum, Finset.prod_const_one]
  nlinarith only [hnorm, norm_nonneg (copies p t)]

theorem reference_overlap (p : ℝ) (t : ℕ) :
    ⟪reference t, copies p t⟫_ℂ = ((Real.sqrt (1 - p) ^ t : ℝ) : ℂ) := by
  simp [reference, EuclideanSpace.inner_single_left, copies, amplitude]

theorem copies_zero (t : ℕ) : copies 0 t = reference t := by
  have hnorm := copies_normalized (p := 0) (by simp) t
  have hdiff : ‖reference t - copies 0 t‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, reference_overlap]
    norm_num [reference, hnorm]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff))).symm

theorem squared_overlap {p : ℝ} (hp : p ≤ 1) (t : ℕ) :
    ‖⟪reference t, copies p t⟫_ℂ‖ ^ 2 = (1 - p) ^ t := by
  rw [reference_overlap, Complex.norm_of_nonneg (by positivity), ← pow_mul, mul_comm t 2,
    pow_mul, Real.sq_sqrt (sub_nonneg.mpr hp)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Common complex linear isometries include unitary evolutions and embeddings
with fixed ancillas. Finite tensor powers retain a nonzero overlap for p<1. -/
theorem isometry_preserves_nonorthogonality {t : ℕ} {p : ℝ} (hp : p < 1)
    (U : Register t →ₗᵢ[ℂ] E) : ⟪U (reference t), U (copies p t)⟫_ℂ ≠ 0 := by
  rw [U.inner_map_map, reference_overlap]
  exact_mod_cast (pow_pos (Real.sqrt_pos.2 (sub_pos.mpr hp)) t).ne'

/-- The Born probability of the accepting outcome of a two-outcome projective measurement. -/
def yesProbability (S : Submodule ℂ E) [S.HasOrthogonalProjection] (u : E) : ℝ :=
  ‖S.orthogonalProjection u‖ ^ 2

private theorem binary_probability_geometry {a b c d s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hs : 0 ≤ s)
    (hx : a ^ 2 + b ^ 2 = 1) (hy : c ^ 2 + d ^ 2 = 1) (hover : s ≤ a * c + b * d) :
    s ^ 2 + (c ^ 2 - a ^ 2) ^ 2 ≤ 1 := by
  have hcross : b * c + a * d ≤ 1 := by
    nlinarith only [sq_nonneg (b - c), sq_nonneg (a - d), hx, hy]
  have hfac : c ^ 2 - a ^ 2 = (b * c - a * d) * (b * c + a * d) := by
    calc
      _ = c ^ 2 * (a ^ 2 + b ^ 2) - a ^ 2 * (c ^ 2 + d ^ 2) := by rw [hx, hy]; ring
      _ = _ := by ring
  have hdiff : (c ^ 2 - a ^ 2) ^ 2 ≤ (b * c - a * d) ^ 2 := by
    rw [hfac, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa using pow_le_pow_left₀ (by positivity) hcross 2)
  calc
    _ ≤ (a * c + b * d) ^ 2 + (b * c - a * d) ^ 2 := add_le_add (pow_le_pow_left₀ hs hover 2) hdiff
    _ = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by ring
    _ = 1 := by rw [hx, hy, one_mul]

/-- Pure-state measurement bias bound. Every accepting subspace obeys it,
including one acting jointly on the entire output register. -/
theorem projective_bias_bound (S : Submodule ℂ E) [S.HasOrthogonalProjection] {x y : E}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖⟪x, y⟫_ℂ‖ ^ 2 + (yesProbability S y - yesProbability S x) ^ 2 ≤ 1 := by
  have hparts : ⟪x, y⟫_ℂ =
      ⟪S.orthogonalProjection x, S.orthogonalProjection y⟫_ℂ +
      ⟪Sᗮ.orthogonalProjection x, Sᗮ.orthogonalProjection y⟫_ℂ := by
    rw [Submodule.inner_orthogonalProjection_eq_of_mem_left,
      Submodule.inner_orthogonalProjection_eq_of_mem_left, ← inner_add_left,
      Submodule.orthogonalProjection_add_orthogonalProjection_orthogonal]
  apply binary_probability_geometry
    (a := ‖S.orthogonalProjection x‖) (b := ‖Sᗮ.orthogonalProjection x‖)
    (c := ‖S.orthogonalProjection y‖) (d := ‖Sᗮ.orthogonalProjection y‖)
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
  · simpa [hx] using (Submodule.norm_sq_eq_add_norm_sq_projection x S).symm
  · simpa [hy] using (Submodule.norm_sq_eq_add_norm_sq_projection y S).symm
  · rw [hparts]
    exact (norm_add_le _ _).trans
      (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

/-- A common deterministic evolution followed by a projective readout cannot
perfectly separate these two states, however large the finite copy budget. -/
theorem perfect_readout_impossible {t : ℕ} {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1)
    (U : Register t →ₗᵢ[ℂ] E) (S : Submodule ℂ E) [S.HasOrthogonalProjection] :
    ¬ (yesProbability S (U (reference t)) = 0 ∧ yesProbability S (U (copies p t)) = 1) := by
  rintro ⟨hno, hyes⟩
  have hp' : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp, hlt.le⟩
  have h := projective_bias_bound S (x := U (reference t)) (y := U (copies p t))
    (by simp [reference]) (by simp [copies_normalized hp'])
  rw [U.inner_map_map, squared_overlap hlt.le, hno, hyes] at h
  linarith only [h, pow_pos (sub_pos.mpr hlt) t]

/-- Both conditional error probabilities at most 1/3 force (1-p)^t ≤ 8/9,
and hence t*p ≥ 1/9, even after a common isometry and an arbitrary joint projection. -/
theorem collective_copy_bound {t : ℕ} {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (U : Register t →ₗᵢ[ℂ] E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (hno : yesProbability S (U (reference t)) ≤ 1 / 3)
    (hyes : 2 / 3 ≤ yesProbability S (U (copies p t))) :
    (1 - p) ^ t ≤ 8 / 9 ∧ 1 / 9 ≤ (t : ℝ) * p := by
  have h := projective_bias_bound S (x := U (reference t)) (y := U (copies p t))
    (by simp [reference]) (by simp [copies_normalized hp])
  rw [U.inner_map_map, squared_overlap hp.2] at h
  have hdelta : 1 / 3 ≤ yesProbability S (U (copies p t)) - yesProbability S (U (reference t)) := by
    linarith only [hno, hyes]
  have hmiss : (1 - p) ^ t ≤ 8 / 9 := by
    linarith only [h, pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 3) hdelta 2]
  have hbernoulli := one_add_mul_sub_le_pow (a := 1 - p) (by linarith [hp.2]) t
  exact ⟨hmiss, by linarith⟩

theorem unique_sat_copy_bound (n : ℕ) {t : ℕ}
    (U : Register t →ₗᵢ[ℂ] E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (hno : yesProbability S (U (copies (satRate ([[]] : Std.Sat.CNF (Fin n))) t)) ≤ 1 / 3)
    (hyes : 2 / 3 ≤ yesProbability S (U (copies (satRate (allTrueCNF n)) t))) :
    2 ^ n ≤ 9 * t := by
  rw [satRate_contradiction, copies_zero] at hno
  have h := (collective_copy_bound (satRate_mem _) U S hno hyes).2
  rw [satRate_allTrue, mul_one_div, le_div_iff₀ (by positivity)] at h
  exact_mod_cast (show (2 : ℝ) ^ n ≤ 9 * (t : ℝ) by linarith only [h])

end

end PhysicalPnp.QuantumReadout
