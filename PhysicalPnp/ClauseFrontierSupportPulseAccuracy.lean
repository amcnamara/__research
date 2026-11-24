import PhysicalPnp.ClauseFrontierSupportPulseOptimal

/-! At bounded error a shifted Ramsey analysis phase balances the two
conditional errors. The required exposure at error one third is attained
on a single qubit and is optimal over common-control protocols. -/
namespace PhysicalPnp.ClauseFrontierSupportPulse

open QuantumSearchPulse (action)
open QuantumReadout (yesProbability)
open scoped InnerProductSpace
noncomputable section

variable {W : ℕ→Type*} [∀i,NormedAddCommGroup (W i)] [∀i,InnerProductSpace ℂ (W i)]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Before the candidates can be orthogonal the probability gap is at most
the sine of their accumulated angular budget. -/
theorem short_bias (P : Schedule W) (p q : ℝ) (v : Register (W 0)) (unit : ‖v‖=1)
    (j : ℕ) (U : Register (W j)→ₗᵢ[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (short : |p-q| * action P.duration j≤Real.pi/2) :
    |yesProbability S (U (run P p v j))-yesProbability S (U (run P q v j))| ≤
      Real.sin (|p-q| * action P.duration j) := by
  let x:=U (run P p v j)
  let y:=U (run P q v j)
  let T:=|p-q| * action P.duration j
  have ux : ‖x‖=1 := by simp only [x,U.norm_map,run_norm,unit]
  have uy : ‖y‖=1 := by simp only [y,U.norm_map,run_norm,unit]
  have t0 : 0≤T := mul_nonneg (abs_nonneg _) (QuantumSearchPulse.action_nonneg ..)
  have tpi : T≤Real.pi := short.trans (by linarith [Real.pi_pos])
  have angle : separation x y≤T := by
    dsimp only [x,y]
    rw [separation_map]
    exact accumulated_angle P p q v unit j
  have inner : |(⟪x,y⟫_ℂ).re|≤1 := by
    have upper := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm x y)
    simpa only [ux,uy,mul_one] using upper
  have cs : Real.cos (separation x y)=(⟪x,y⟫_ℂ).re :=
    Real.cos_arccos (abs_le.mp inner).1 (abs_le.mp inner).2
  have order:=Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) tpi angle
  change Real.cos T≤Real.cos (separation x y) at order
  rw [cs] at order
  have cosPos : 0≤Real.cos T := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],short⟩
  have sq:=pow_le_pow_left₀ cosPos (order.trans (Complex.re_le_norm _)) 2
  have measured:=QuantumReadout.projective_bias_bound S ux uy
  change |yesProbability S x-yesProbability S y|≤Real.sin T
  apply le_of_sq_le_sq _ (Real.sin_nonneg_of_nonneg_of_le_pi t0 tpi)
  rw [sq_abs]
  nlinarith only [sq,measured,Real.sin_sq_add_cos_sq T]

/-- Lower bound in the calibrated two-sided 1/3-error experiment. -/
theorem third_time (P : Schedule W) (p q : ℝ) (v : Register (W 0)) (unit : ‖v‖=1)
    (j : ℕ) (U : Register (W j)→ₗᵢ[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (no : yesProbability S (U (run P q v j))≤1/3)
    (yes : 2/3≤yesProbability S (U (run P p v j))) :
    Real.arcsin (1/3) ≤ |p-q| * action P.duration j := by
  by_cases small : |p-q| * action P.duration j≤Real.pi/2
  · have budget:=short_bias P p q v unit j U S small
    have nonneg:=mul_nonneg (abs_nonneg (p-q)) (QuantumSearchPulse.action_nonneg P.duration j)
    apply (Real.arcsin_le_iff_le_sin (by norm_num : (1/3:ℝ)∈Set.Icc (-1) 1)
      ⟨by linarith [Real.pi_pos],small⟩).mpr
    have diff:=(le_abs_self _).trans budget
    linarith only [no,yes,diff]
  · exact (Real.arcsin_le_pi_div_two _).trans (le_of_not_ge small)

/-- This is a public output analysis phase for two specified candidate
rates. It can be outside [0,1] and is implemented solely by the detector. -/
def analyzer (p q t : ℝ) := ramsey ((p+q)/2 - Real.pi/(4*t)) t

theorem symmetric_rates (p q t : ℝ) (time : t≠0) :
    yesProbability (analyzer p q t) (pulse q t balanced)=(1-Real.sin ((p-q)*t))/2 ∧
      yesProbability (analyzer p q t) (pulse p t balanced)=(1+Real.sin ((p-q)*t))/2 := by
  let s := (p+q)/2-Real.pi/(4*t)
  have off : 2*((q-s)*t)=Real.pi/2-(p-q)*t := by dsimp [s]; field_simp; ring
  have on : 2*((p-s)*t)=(p-q)*t+Real.pi/2 := by dsimp [s]; field_simp; ring
  change yesProbability (ramsey s t) _=_ ∧ yesProbability (ramsey s t) _=_
  rw [ramsey_rate,ramsey_rate,Real.sin_sq_eq_half_sub,Real.sin_sq_eq_half_sub,off,on,
    Real.cos_pi_div_two_sub,Real.cos_add_pi_div_two]
  constructor <;> ring

/-- A balanced one-pulse readout meets both thresholds exactly. -/
theorem third_attained (p : ℝ) (hp : 0<p) (t : ℝ) (clock : t=Real.arcsin (1/3)/p) :
    yesProbability (analyzer p 0 t) (pulse 0 t balanced)=1/3 ∧
      yesProbability (analyzer p 0 t) (pulse p t balanced)=2/3 := by
  have pos : 0<Real.arcsin (1/3) := Real.arcsin_pos.mpr (by norm_num)
  have u:=symmetric_rates p 0 t (by rw [clock]; positivity)
  have arg : (p-0)*t=Real.arcsin (1/3) := by rw [sub_zero,clock]; field_simp
  rw [arg,Real.sin_arcsin (by norm_num) (by norm_num)] at u
  norm_num at u
  exact u

end
end PhysicalPnp.ClauseFrontierSupportPulse
