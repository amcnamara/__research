import PhysicalPnp.PlanarLeafNoise

/-! Reversible queries to the canonical two-by-two rotation determined by a single marginal.
The workspace and intervening gates are shared between the two candidate oracles.
The hybrid argument compares states after each individual call.
[Bennett, Bernstein, Brassard and Vazirani](https://arxiv.org/abs/quant-ph/9701001)
[Brassard, Høyer, Mosca and Tapp](https://arxiv.org/abs/quant-ph/0005055) -/
namespace PhysicalPnp.LeafRotation

noncomputable section
open scoped InnerProductSpace

/-- An arbitrary finite complex workspace basis and one query qubit. -/
abbrev Register (ι : Type*) := EuclideanSpace ℂ (ι × Bool)

inductive Direction where
  | forward
  | inverse
  | idle
  deriving DecidableEq

def Direction.reverse : Direction → Direction
  | .forward => .inverse
  | .inverse => .forward
  | .idle => .idle

def cosine (p : ℝ) : Direction → ℝ
  | .idle => 1
  | _ => Real.sqrt (1-p)

def sine (p : ℝ) : Direction → ℝ
  | .forward => Real.sqrt p
  | .inverse => - Real.sqrt p
  | .idle => 0

/-- Complex amplitudes for a real plane rotation acting on the query qubit. -/
def row (a b : ℝ) (x y : ℂ) : Bool → ℂ
  | false => (a:ℂ)*x - (b:ℂ)*y
  | true => (b:ℂ)*x + (a:ℂ)*y

private theorem row_norm (a b : ℝ) (x y : ℂ) :
    ‖row a b x y false‖^2 + ‖row a b x y true‖^2 = (a^2+b^2)*(‖x‖^2+‖y‖^2) := by
  simp [row, Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

variable {ι : Type*} [Fintype ι]

private def rows (a b : ι → ℝ) : Register ι →ₗ[ℂ] Register ι where
  toFun v := (WithLp.equiv 2 _).symm (fun j =>
    row (a j.1) (b j.1) (v (j.1,false)) (v (j.1,true)) j.2)
  map_add' v w := by
    apply (WithLp.equiv 2 _).injective
    funext ⟨i,j⟩
    change row _ _ (v (i,false)+w (i,false)) (v (i,true)+w (i,true)) j =
      row _ _ _ _ j + row _ _ _ _ j
    cases j <;> simp [row] <;> ring
  map_smul' c v := by
    apply (WithLp.equiv 2 _).injective
    funext ⟨i,j⟩
    change row _ _ (c*v (i,false)) (c*v (i,true)) j = c * row _ _ _ _ j
    cases j <;> simp [row] <;> ring

private theorem rows_norm (a b : ι → ℝ) (v : Register ι) :
    ‖rows a b v‖^2 = ∑ i, (a i^2+b i^2)*(‖v (i,false)‖^2+‖v (i,true)‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool, add_comm]
  exact row_norm _ _ _ _

private theorem register_norm (v : Register ι) :
    ‖v‖^2 = ∑ i, (‖v (i,false)‖^2+‖v (i,true)‖^2) := by
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
  simp [Fintype.sum_bool, add_comm]

/-- The workspace can coherently choose a forward, inverse or inactive branch on each call. -/
def oracle (p : ℝ) (control : ι → Direction) : Register ι →ₗ[ℂ] Register ι :=
  rows (fun i => cosine p (control i)) (fun i => sine p (control i))

theorem first_column (p : ℝ) :
    (row (cosine p .forward) (sine p .forward) 1 0 false,
      row (cosine p .forward) (sine p .forward) 1 0 true) =
    ((Real.sqrt (1-p):ℂ), (Real.sqrt p:ℂ)) := by simp [row, cosine, sine]

private theorem coefficients {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (d : Direction) :
    cosine p d ^ 2 + sine p d ^ 2 = 1 := by
  cases d <;> simp [cosine, sine, Real.sq_sqrt hp.1, Real.sq_sqrt (sub_nonneg.mpr hp.2)]

theorem oracle_norm {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (c : ι → Direction) (v : Register ι) :
    ‖oracle p c v‖ = ‖v‖ := by
  have h : ‖oracle p c v‖^2 = ‖v‖^2 := by
    rw [oracle, rows_norm, register_norm v]
    simp only [coefficients hp, one_mul]
  nlinarith only [h, norm_nonneg v, norm_nonneg (oracle p c v)]

private theorem row_inverse {a b : ℝ} (unit : a^2+b^2=1) (x y : ℂ) (d : Bool) :
    row a (-b) (row a b x y false) (row a b x y true) d = (if d then y else x) := by
  have h : (a:ℂ)^2+(b:ℂ)^2=1 := by exact_mod_cast unit
  cases d <;> simp [row]
  · linear_combination x*h
  · linear_combination y*h

/-- Reversing every branch implements the true inverse on all workspace states. -/
theorem oracle_reverse {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (c : ι → Direction) (v : Register ι) :
    oracle p (fun i => (c i).reverse) (oracle p c v) = v := by
  apply (WithLp.equiv 2 _).injective
  funext ⟨i,d⟩
  change row (cosine p (c i).reverse) (sine p (c i).reverse)
    (row _ _ (v (i,false)) (v (i,true)) false) (row _ _ (v (i,false)) (v (i,true)) true) d = _
  have hc : cosine p (c i).reverse = cosine p (c i) := by cases c i <;> rfl
  have hs : sine p (c i).reverse = -sine p (c i) := by cases c i <;> simp [Direction.reverse,sine]
  rw [hc, hs, row_inverse (coefficients hp _)]
  cases d <;> rfl

private theorem rows_sub (a b a' b' : ι → ℝ) (v : Register ι) :
    rows a b v - rows a' b' v = rows (a-a') (b-b') v := by
  apply (WithLp.equiv 2 _).injective
  funext ⟨i,d⟩
  change row (a i) (b i) _ _ d - row (a' i) (b' i) _ _ d =
    row (a i-a' i) (b i-b' i) _ _ d
  cases d <;> simp [row] <;> ring

private theorem sqrt_lipschitz {a b : ℝ} (ha : 1/4 ≤ a) (hb : 1/4 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a-b| := by
  have sq_a := Real.sq_sqrt (by linarith : 0 ≤ a)
  have sq_b := Real.sq_sqrt (by linarith : 0 ≤ b)
  have half_a : 1/2 ≤ Real.sqrt a := by nlinarith only [ha, sq_a, Real.sqrt_nonneg a]
  have half_b : 1/2 ≤ Real.sqrt b := by nlinarith only [hb, sq_b, Real.sqrt_nonneg b]
  have iden : (Real.sqrt a - Real.sqrt b)*(Real.sqrt a + Real.sqrt b) = a-b := by
    nlinarith only [sq_a, sq_b]
  rw [← iden, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sqrt a + Real.sqrt b)]
  exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)

private theorem coefficient_gap {p r : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4))
    (hr : r ∈ Set.Icc (1/4:ℝ) (3/4)) (d : Direction) :
    (cosine p d-cosine r d)^2+(sine p d-sine r d)^2 ≤ (2*|p-r|)^2 := by
  have a := sqrt_lipschitz hp.1 hr.1
  have b := sqrt_lipschitz (by linarith [hp.2] : 1/4 ≤ 1-p) (by linarith [hr.2] : 1/4 ≤ 1-r)
  rw [show (1-p)-(1-r) = -(p-r) by ring, abs_neg] at b
  have aa := pow_le_pow_left₀ (abs_nonneg _) a 2
  have bb := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs, sq_abs] at aa bb
  rw [mul_pow, sq_abs]
  cases d <;> simp only [cosine, sine, sq_abs, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_add] <;> nlinarith only [aa,bb,sq_nonneg (p-r)]

/-- A single controlled query has a uniform Lipschitz bound over all unit inputs. -/
theorem oracle_difference {p r : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4))
    (hr : r ∈ Set.Icc (1/4:ℝ) (3/4)) (c : ι → Direction) (v : Register ι) :
    ‖oracle p c v - oracle r c v‖ ≤ 2*|p-r| * ‖v‖ := by
  have h : ‖oracle p c v - oracle r c v‖^2 ≤ (2*|p-r|)^2*‖v‖^2 := by
    rw [oracle, oracle, rows_sub, rows_norm, register_norm v, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (coefficient_gap hp hr (c i)) (by positivity)
  rw [← mul_pow] at h
  exact le_of_sq_le_sq h (by positivity)

/-- An oracle-independent schedule. A workspace-dependent direction is a coherent control.
The arbitrary isometry after each query may mix the workspace and query qubit. -/
structure Program (ι : Type*) [Fintype ι] where
  control : ℕ → ι → Direction
  gate : ℕ → Register ι →ₗᵢ[ℂ] Register ι

def run (P : Program ι) (p : ℝ) (v : Register ι) : ℕ → Register ι
  | 0 => v
  | t+1 => P.gate t (oracle p (P.control t) (run P p v t))

theorem run_norm (P : Program ι) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1)
    (v : Register ι) (t : ℕ) : ‖run P p v t‖ = ‖v‖ := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run, LinearIsometry.norm_map, oracle_norm hp, ih]

private theorem probability {p : ℝ} (h : p ∈ Set.Icc (1/4:ℝ) (3/4)) : p ∈ Set.Icc (0:ℝ) 1 :=
  ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Replacing one controlled call at a time bounds the final Euclidean separation. -/
theorem hybrid (P : Program ι) {p r : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4))
    (hr : r ∈ Set.Icc (1/4:ℝ) (3/4)) (v : Register ι) (t : ℕ) :
    ‖run P p v t - run P r v t‖ ≤ t*(2*|p-r|)*‖v‖ := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    let x := run P p v t
    let y := run P r v t
    let c := P.control t
    change ‖P.gate t (oracle p c x) - P.gate t (oracle r c y)‖ ≤ _
    rw [← LinearIsometry.map_sub, LinearIsometry.norm_map]
    calc ‖oracle p c x - oracle r c y‖ ≤
            ‖oracle p c x - oracle p c y‖ + ‖oracle p c y - oracle r c y‖ := by
           simpa only [dist_eq_norm] using dist_triangle (oracle p c x) (oracle p c y) (oracle r c y)
         _ ≤ t*(2*|p-r|)*‖v‖ + 2*|p-r| * ‖v‖ := by
           rw [← map_sub, oracle_norm (probability hp)]
           have d := oracle_difference hp hr c y
           rw [show ‖y‖ = ‖v‖ from run_norm _ (probability hr) _ _] at d
           exact add_le_add ih d
         _ = _ := by push_cast; ring

open QuantumReadout (yesProbability)

private theorem born_lipschitz {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (S : Submodule ℂ E) [S.HasOrthogonalProjection] {x y : E} (hx : ‖x‖=1) (hy : ‖y‖=1) :
    |yesProbability S x-yesProbability S y| ≤ ‖x-y‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, @norm_sub_sq ℂ, hx, hy]
  have bias := QuantumReadout.projective_bias_bound S hx hy
  have realpart := RCLike.re_le_norm (⟪x,y⟫_ℂ)
  nlinarith only [bias, realpart, sq_nonneg (‖⟪x,y⟫_ℂ‖-1)]

/-- Arbitrary final isometric embedding and projective readout of the joint workspace. -/
theorem query_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : Program ι) {p r : ℝ} (hp : p ∈ Set.Icc (1/4:ℝ) (3/4)) (hr : r ∈ Set.Icc (1/4:ℝ) (3/4))
    (v : Register ι) (unit : ‖v‖=1) (t : ℕ) (U : Register ι →ₗᵢ[ℂ] E)
    (S : Submodule ℂ E) [S.HasOrthogonalProjection] (yes : 2/3 ≤ yesProbability S (U (run P p v t)))
    (no : yesProbability S (U (run P r v t)) ≤ 1/3) : 1 ≤ 6*(t:ℝ)*|p-r| := by
  have upper := hybrid P hp hr v t
  rw [unit, mul_one] at upper
  have obs := born_lipschitz S
    (show ‖U (run P p v t)‖=1 by rw [U.norm_map, run_norm P (probability hp), unit])
    (show ‖U (run P r v t)‖=1 by rw [U.norm_map, run_norm P (probability hr), unit])
  rw [← U.map_sub, U.norm_map] at obs
  have delta := (le_abs_self _).trans (obs.trans upper)
  linarith only [yes, no, delta]

open PlanarSpinGrid (Problem)
open PlanarLeafNoise (rate)

private theorem rate_band (D : Problem w m) (i : Fin w) (hm : 0 < m) (l : ℕ) :
    rate D i l ∈ Set.Icc (1/4:ℝ) (3/4) := by
  have h := PlanarLeafNoise.rate_center D i hm (Nat.zero_le l)
  norm_num at h
  obtain ⟨lo,hi⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

/-- Two grids may use different lengths, both at least n.
Only the single marginal rotation is supplied to the protocol. -/
theorem planar_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (D : Problem w m) (i : Fin w) (hm : 0 < m) (D' : Problem w' m') (i' : Fin w') (hm' : 0 < m')
    {n l r : ℕ} (hl : n ≤ l) (hr : n ≤ r) (P : Program ι) (v : Register ι) (unit : ‖v‖=1)
    (t : ℕ) (U : Register ι →ₗᵢ[ℂ] E) (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (yes : 2/3 ≤ yesProbability S (U (run P (rate D i l) v t)))
    (no : yesProbability S (U (run P (rate D' i' r) v t)) ≤ 1/3) : 3^(n+1) ≤ 6*t := by
  have necessary := query_budget P (rate_band D i hm l) (rate_band D' i' hm' r) v unit t U S yes no
  have cap := PlanarLeafNoise.pair_gap D i hm D' i' hm' hl hr
  have bound := necessary.trans (mul_le_mul_of_nonneg_left cap (by positivity))
  rw [mul_one_div, one_le_div (by positivity)] at bound
  exact_mod_cast bound

/-- Common witness width, with each verifier formula's own calibrated wire length. -/
theorem calibrated_budget {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (F : LocalReferenceSpin.Formula w) (G : LocalReferenceSpin.Formula w') (width : ℕ)
    (P : Program ι) (v : Register ι) (unit : ‖v‖=1) (t : ℕ) (U : Register ι →ₗᵢ[ℂ] E)
    (S : Submodule ℂ E) [S.HasOrthogonalProjection]
    (yes : 2/3 ≤ yesProbability S (U (run P (FixedBathVerifier.population F
      (FixedBathVerifier.length width (PlanarVerifierReadout.maxEnergy F)) : ℚ) v t)))
    (no : yesProbability S (U (run P (FixedBathVerifier.population G
      (FixedBathVerifier.length width (PlanarVerifierReadout.maxEnergy G)) : ℚ) v t)) ≤ 1/3) :
    3^(width+2) ≤ 6*t := by
  have le (C : ℕ) : width+1 ≤ FixedBathVerifier.length width C := le_max_left _ _
  exact planar_budget (PlanarVerifierReadout.problem F) (PlanarVerifierReadout.refRow F)
    (PlanarVerifierReadout.columns_pos F) (PlanarVerifierReadout.problem G) (PlanarVerifierReadout.refRow G)
    (PlanarVerifierReadout.columns_pos G) (le _) (le _) P v unit t U S yes no

end
end PhysicalPnp.LeafRotation
