import PhysicalPnp.LeafRotation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A calibrated one-qubit experiment for distinguishing two specified Bernoulli rotations.
The query count and final projective measurement use the two supplied candidate rates.
The resource bound charges oracle calls and assumes ideal control of that measurement.
Sequential discrimination of known unitary operations is studied by
[Duan, Feng and Ying](https://doi.org/10.1103/PhysRevLett.98.100503). -/
namespace PhysicalPnp.RotationReadout

noncomputable section
open LeafRotation
open QuantumReadout (yesProbability)
open scoped InnerProductSpace

def angle (p : ℝ) := Real.arcsin (Real.sqrt p)

def ket (θ : ℝ) : Register Unit := (WithLp.equiv 2 _).symm (fun j =>
  if j.2 then (Real.sin θ : ℂ) else (Real.cos θ : ℂ))

private theorem sqrt_mem {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) :
    Real.sqrt p ∈ Set.Icc (-1:ℝ) 1 := by
  have nonneg := Real.sqrt_nonneg p
  have sq := Real.sq_sqrt (by linarith [hp.1] : 0 ≤ p)
  exact ⟨by linarith, by nlinarith [hp.2]⟩

private theorem sin_angle {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) :
    Real.sin (angle p) = Real.sqrt p := Real.sin_arcsin' (sqrt_mem hp)

private theorem cos_angle {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) :
    Real.cos (angle p) = Real.sqrt (1-p) := by
  rw [angle, Real.cos_arcsin, Real.sq_sqrt (by linarith [hp.1] : 0 ≤ p)]

theorem angle_band {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) :
    angle p ∈ Set.Icc (Real.pi/6) (Real.pi/3) := by
  have sq := Real.sq_sqrt (by linarith [hp.1] : 0 ≤ p)
  have sq3 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have πpos := Real.pi_pos
  constructor
  · apply (Real.le_arcsin_iff_sin_le ⟨by linarith, by linarith⟩ (sqrt_mem hp)).2
    rw [Real.sin_pi_div_six]
    nlinarith only [sq, hp.1, Real.sqrt_nonneg p]
  · apply (Real.arcsin_le_iff_le_sin (sqrt_mem hp) ⟨by linarith, by linarith⟩).2
    rw [Real.sin_pi_div_three]
    nlinarith only [sq, hp.2, sq3, Real.sqrt_nonneg 3, Real.sqrt_nonneg p]

theorem ket_norm (θ : ℝ) : ‖ket θ‖ = 1 := by
  have sq : ‖ket θ‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    simp only [Fintype.sum_unique, Fintype.sum_bool]
    change ‖((Real.sin θ : ℝ):ℂ)‖^2 + ‖((Real.cos θ : ℝ):ℂ)‖^2 = 1
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sin_sq_add_cos_sq]
  nlinarith only [sq, norm_nonneg (ket θ)]

private theorem inner_ket (a b : ℝ) : ⟪ket a,ket b⟫_ℂ = (Real.cos (b-a):ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fintype.sum_bool]
  change ⟪((Real.sin a:ℝ):ℂ), ((Real.sin b:ℝ):ℂ)⟫_ℂ +
    ⟪((Real.cos a:ℝ):ℂ), ((Real.cos b:ℝ):ℂ)⟫_ℂ = _
  simp only [RCLike.inner_apply, Complex.conj_ofReal, Real.cos_sub, Complex.ofReal_add, Complex.ofReal_mul]
  ring

/-- The circuit repeatedly applies the forward oracle on a single qubit. -/
def repeatForward : Program Unit where
  control := fun _ _ => .forward
  gate := fun _ => LinearIsometry.id

private theorem oracle_ket {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) (θ : ℝ) :
    oracle p (fun (_ : Unit) => .forward) (ket θ) = ket (angle p + θ) := by
  apply (WithLp.equiv 2 _).injective
  funext ⟨_,d⟩
  change row (Real.sqrt (1-p)) (Real.sqrt p) (Real.cos θ:ℂ) (Real.sin θ:ℂ) d =
    (if d then (Real.sin (angle p+θ):ℂ) else (Real.cos (angle p+θ):ℂ))
  rw [← sin_angle hp, ← cos_angle hp]
  cases d <;> simp [row, Real.sin_add, Real.cos_add]

theorem run_exact {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) (t : ℕ) :
    run repeatForward p (ket 0) t = ket (t*angle p) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    rw [run, ih]
    change oracle p (fun (_ : Unit) => .forward) (ket _) = _
    rw [oracle_ket hp]
    exact congrArg ket (by push_cast; ring)

/-- The accepting line is perpendicular to the final state for reference candidate r. -/
def accepting (r : ℝ) (t : ℕ) : Submodule ℂ (Register Unit) :=
  Submodule.span ℂ {ket (t*angle r + Real.pi/2)}

theorem acceptance {p : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) (r : ℝ) (t : ℕ) :
    yesProbability (accepting r t) (run repeatForward p (ket 0) t) =
      (Real.sin (t*(angle p-angle r)))^2 := by
  rw [run_exact hp]
  let a := (t:ℝ)*angle r+Real.pi/2
  let b := (t:ℝ)*angle p
  change ‖(((ℂ ∙ ket a).orthogonalProjection (ket b) : Register Unit))‖^2 = _
  rw [Submodule.orthogonalProjection_unit_singleton ℂ (ket_norm a), norm_smul, ket_norm a, mul_one,
    inner_ket, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have eq : b-a = (t:ℝ)*(angle p-angle r)-Real.pi/2 := by dsimp [a,b]; ring
  rw [eq, Real.cos_sub_pi_div_two]

theorem reference_rejected {r : ℝ} (hr : r ∈ Set.Icc (1/4:ℝ) (3/4)) (t : ℕ) :
    yesProbability (accepting r t) (run repeatForward r (ket 0) t) = 0 := by
  simp [acceptance hr]

private theorem sin_sq_gap (a b : ℝ) : |(Real.sin a)^2-(Real.sin b)^2| ≤ |a-b| := by
  have eq : (Real.sin a)^2-(Real.sin b)^2 = Real.sin (a+b) * Real.sin (a-b) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination (Real.sin b)^2 * Real.sin_sq_add_cos_sq a -
      (Real.sin a)^2 * Real.sin_sq_add_cos_sq b
  rw [eq, abs_mul]
  exact (mul_le_mul (abs_le.mpr ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩) Real.abs_sin_le_abs
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem gap_le_angle {p r : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4))
    (hr : r ∈ Set.Icc (1/4:ℝ) (3/4)) : |p-r| ≤ |angle p-angle r| := by
  simpa only [sin_angle hp, sin_angle hr, Real.sq_sqrt (by linarith [hp.1] : 0 ≤ p),
    Real.sq_sqrt (by linarith [hr.1] : 0 ≤ r)] using sin_sq_gap (angle p) (angle r)

/-- The chosen count guarantees a relative angle between pi/3 and pi/2. -/
def queries (p r : ℝ) := ⌈(Real.pi/3)/|angle p-angle r|⌉₊

/-- When both candidate rates are known and different, a single qubit, repeated
forward calls and the calibrated final projector distinguish them with bounded error. -/
theorem specified_pair {p r : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4))
    (hr : r ∈ Set.Icc (1/4:ℝ) (3/4)) (ne : p ≠ r) :
    (queries p r : ℝ) < Real.pi/(3*|p-r|)+1 ∧
      3/4 ≤ yesProbability (accepting r (queries p r)) (run repeatForward p (ket 0) (queries p r)) ∧
      yesProbability (accepting r (queries p r)) (run repeatForward r (ket 0) (queries p r)) = 0 := by
  let d := |angle p-angle r|
  have gap := abs_pos.mpr (sub_ne_zero.mpr ne)
  have toAngle : |p-r| ≤ d := gap_le_angle hp hr
  have pos := gap.trans_le toAngle
  have width : d ≤ Real.pi/6 := abs_le.mpr
    ⟨by linarith only [(angle_band hp).1, (angle_band hr).2],
     by linarith only [(angle_band hp).2, (angle_band hr).1]⟩
  have ceil_lt : (queries p r:ℝ) < (Real.pi/3)/d+1 :=
    Nat.ceil_lt_add_one (by positivity : 0 ≤ (Real.pi/3)/d)
  have ceil_ge : (Real.pi/3)/d ≤ (queries p r:ℝ) := Nat.le_ceil _
  have low : Real.pi/3 ≤ (queries p r:ℝ)*d := (div_le_iff₀ pos).mp ceil_ge
  have high : (queries p r:ℝ)*d ≤ Real.pi/2 := by
    have lt := mul_lt_mul_of_pos_right ceil_lt pos
    rw [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at lt
    linarith only [lt,width]
  refine ⟨ceil_lt.trans_le ?_, ?_, reference_rejected hr _⟩
  · apply add_le_add_right
    rw [← div_div]
    exact div_le_div_of_nonneg_left (by positivity) gap toAngle
  · rw [acceptance hp]
    have sinlow := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ Real.pi/3) high low
    rw [Real.sin_pi_div_three] at sinlow
    have sq := pow_le_pow_left₀ (by positivity : 0 ≤ Real.sqrt 3/2) sinlow 2
    have good : 3/4 ≤ (Real.sin ((queries p r:ℝ)*d))^2 := by
      nlinarith only [sq, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    by_cases sign : 0 ≤ angle p-angle r
    · simpa only [d, abs_of_nonneg sign] using good
    · simpa only [d, abs_of_neg (lt_of_not_ge sign), mul_neg, Real.sin_neg, neg_sq] using good

open PlanarSpinGrid (Problem)
open PlanarLeafNoise (rate)

/-- For specified planar grids the upper bound uses their actual marginal separation. -/
theorem planar_pair (D : Problem w m) (i : Fin w) (hm : 0 < m) (l : ℕ)
    (D' : Problem w' m') (i' : Fin w') (hm' : 0 < m') (l' : ℕ) (ne : rate D i l ≠ rate D' i' l') :
    let p := rate D i l
    let r := rate D' i' l'
    let t := queries p r
    (t : ℝ) < Real.pi/(3*|p-r|)+1 ∧
      3/4 ≤ yesProbability (accepting r t) (run repeatForward p (ket 0) t) ∧
      yesProbability (accepting r t) (run repeatForward r (ket 0) t) = 0 := by
  have mem {u k : ℕ} (G : Problem u k) (j : Fin u) (hk : 0 < k) (n : ℕ) :
      rate G j n ∈ Set.Icc (1/4:ℝ) (3/4) := by
    have h := PlanarLeafNoise.rate_center G j hk (Nat.zero_le n)
    norm_num at h
    obtain ⟨lo,hi⟩ := abs_le.mp h
    exact ⟨by linarith, by linarith⟩
  exact specified_pair (mem D i hm l) (mem D' i' hm' l') ne

/-- Four forward calls distinguish the two endpoint rates of a single fixed-bath bond. -/
theorem four_call_control :
    yesProbability (accepting (1/3) 4) (run repeatForward (2/3) (ket 0) 4) = 6272/6561 ∧
    yesProbability (accepting (1/3) 4) (run repeatForward (1/3) (ket 0) 4) = 0 := by
  have hp : (2/3:ℝ) ∈ Set.Icc (1/4:ℝ) (3/4) := ⟨by norm_num, by norm_num⟩
  have hr : (1/3:ℝ) ∈ Set.Icc (1/4:ℝ) (3/4) := ⟨by norm_num, by norm_num⟩
  refine ⟨?_, reference_rejected hr _⟩
  rw [acceptance hp]
  let d := angle (2/3)-angle (1/3)
  have s : Real.sin d = 1/3 := by
    rw [show d = angle (2/3)-angle (1/3) from rfl, Real.sin_sub,
      sin_angle hp, cos_angle hr, cos_angle hp, sin_angle hr,
      show (1:ℝ)-1/3=2/3 by norm_num, show (1:ℝ)-2/3=1/3 by norm_num,
      ← sq, ← sq, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num
  have c : Real.cos d ^ 2 = 8/9 := by nlinarith only [s, Real.sin_sq_add_cos_sq d]
  change Real.sin ((4:ℝ)*d)^2 = _
  rw [show (4:ℝ)*d = 2*(2*d) by ring, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul, s, c]
  nlinarith only [c]

end
end PhysicalPnp.RotationReadout
