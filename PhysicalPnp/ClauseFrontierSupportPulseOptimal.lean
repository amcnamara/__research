import PhysicalPnp.ClauseFrontierSupportPulseRamsey
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! At fixed coupling, the Ramsey time is the exact minimum for perfect
discrimination, including protocols with varying ancillary spaces and common
interleaved isometries. We bound the angle between the evolving unit vectors. -/
namespace PhysicalPnp.ClauseFrontierSupportPulse

open QuantumSearchPulse (action chord)
open QuantumReadout (yesProbability)
open scoped InnerProductSpace BigOperators
noncomputable section

section RealGeometry
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem cosine_unit (x y : V) (hx : ‖x‖=1) (hy : ‖y‖=1) :
    Real.cos (Real.arccos ⟪x,y⟫_ℝ)=⟪x,y⟫_ℝ := by
  have side : |⟪x,y⟫_ℝ|≤1 := by simpa only [hx,hy,mul_one] using abs_real_inner_le_norm x y
  exact Real.cos_arccos (abs_le.mp side).1 (abs_le.mp side).2

private theorem perpendicular_norm (x y : V) (hx : ‖x‖=1) (hy : ‖y‖=1)
    (a : ℝ) (cosine : Real.cos a=⟪x,y⟫_ℝ) (positive : 0≤Real.sin a) :
    ‖x-(Real.cos a) • y‖=Real.sin a := by
  apply (sq_eq_sq₀ (norm_nonneg _) positive).mp
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hx,hy,mul_one,Real.norm_eq_abs,
    sq_abs,←cosine]
  nlinarith only [Real.sin_sq_add_cos_sq a]

/-- Resolve the two outer unit vectors along their common middle vector.
Cauchy–Schwarz on the perpendicular components gives the spherical triangle
inequality in every real Hilbert space. -/
private theorem unit_triangle (x y z : V) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    Real.arccos ⟪x,z⟫_ℝ ≤ Real.arccos ⟪x,y⟫_ℝ + Real.arccos ⟪y,z⟫_ℝ := by
  let a:=Real.arccos ⟪x,y⟫_ℝ
  let b:=Real.arccos ⟪y,z⟫_ℝ
  change _≤a+b
  by_cases limit : a+b≤Real.pi
  · have ca : Real.cos a=⟪x,y⟫_ℝ := cosine_unit x y hx hy
    have cb : Real.cos b=⟪y,z⟫_ℝ := cosine_unit y z hy hz
    have sine (r : ℝ) : 0≤Real.sin (Real.arccos r) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
    let u:=x-Real.cos a • y
    let v:=z-Real.cos b • y
    have uu : ‖u‖=Real.sin a := perpendicular_norm x y hx hy a ca (sine _)
    have vv : ‖v‖=Real.sin b := perpendicular_norm z y hz hy b
      (cb.trans (real_inner_comm z y)) (sine _)
    have relation : ⟪u,v⟫_ℝ=⟪x,z⟫_ℝ-Real.cos a*Real.cos b := by
      simp only [u,v,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_self_eq_norm_sq,hy,one_pow,mul_one,←ca,←cb]
      ring
    have lower := (abs_le.mp (abs_real_inner_le_norm u v)).1
    rw [uu,vv,relation] at lower
    have cmp : Real.cos (a+b)≤⟪x,z⟫_ℝ := by rw [Real.cos_add]; linarith only [lower]
    have nonneg : 0≤a+b := add_nonneg (Real.arccos_nonneg _) (Real.arccos_nonneg _)
    simpa only [Real.arccos_cos nonneg limit] using Real.arccos_le_arccos cmp
  · exact (Real.arccos_le_pi _).trans (le_of_not_ge limit)

end RealGeometry

variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Angle in the underlying real unit sphere of the complex Hilbert space. -/
def separation (x y : K) := Real.arccos (⟪x,y⟫_ℂ).re

theorem separation_triangle (x y z : K) (hx : ‖x‖=1) (hy : ‖y‖=1) (hz : ‖z‖=1) :
    separation x z ≤ separation x y + separation y z := by
  letI := InnerProductSpace.rclikeToReal ℂ K
  exact unit_triangle x y z hx hy hz

theorem separation_map (U : K→ₗᵢ[ℂ] H) (x y : K) : separation (U x) (U y)=separation x y := by
  simp [separation,U.inner_map_map]

theorem separation_pulse (p q t : ℝ) (x : Register K) (unit : ‖x‖=1) :
    separation (pulse p t x) (pulse q t x) ≤ |(p-q)*t| := by
  let a:=(p-q)*t
  have distance:=@norm_sub_sq ℂ _ _ _ _ (pulse p t x) (pulse q t x)
  rw [displacement,LinearIsometry.norm_map,LinearIsometry.norm_map,unit,mul_one,
    QuantumSearchPulse.chord_sq] at distance
  have inner : (⟪pulse p t x,pulse q t x⟫_ℂ).re=Real.cos a := by
    change _=Real.cos ((p-q)*t)
    change 2-2*Real.cos ((p-q)*t)=1^2-2*(⟪pulse p t x,pulse q t x⟫_ℂ).re+1^2 at distance
    linarith only [distance]
  change separation _ _ ≤ |a|
  rw [separation,inner]
  by_cases lim : |a|≤Real.pi
  · rw [←Real.cos_abs a,Real.arccos_cos (abs_nonneg a) lim]
  · exact (Real.arccos_le_pi _).trans (le_of_not_ge lim)

variable {W : ℕ→Type*} [∀i,NormedAddCommGroup (W i)] [∀i,InnerProductSpace ℂ (W i)]

theorem accumulated_angle (P : Schedule W) (p q : ℝ) (v : Register (W 0)) (unit : ‖v‖=1) (j : ℕ) :
    separation (run P p v j) (run P q v j) ≤ |p-q| * action P.duration j := by
  induction j with
  | zero=>
    simp [run,separation,inner_self_eq_norm_sq_to_K,unit,action]
  | succ j ih=>
    let x:=run P p v j
    let y:=run P q v j
    let t:=P.duration j
    have ux : ‖x‖=1 := (run_norm ..).trans unit
    have uy : ‖y‖=1 := (run_norm ..).trans unit
    change separation (P.control j (pulse p t x)) (P.control j (pulse q t y))≤_
    rw [separation_map]
    calc
      _ ≤ separation (pulse p t x) (pulse p t y)+separation (pulse p t y) (pulse q t y) :=
        separation_triangle _ _ _ ((LinearIsometry.norm_map ..).trans ux)
          ((LinearIsometry.norm_map ..).trans uy) ((LinearIsometry.norm_map ..).trans uy)
      _ ≤ |p-q| * action P.duration j + |(p-q)*t| := by
        rw [separation_map]
        exact add_le_add ih (separation_pulse p q t y uy)
      _ = _ := by rw [action,action,Finset.sum_range_succ,abs_mul,mul_add]

/-- Orthogonal outputs require relative accumulated angle at least π/2.
This applies to every calibrated joint projective measurement after the
common final isometry. -/
theorem perfect_time (P : Schedule W) (p q : ℝ) (v : Register (W 0)) (unit : ‖v‖=1) (j : ℕ)
    (U : Register (W j)→ₗᵢ[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (no : yesProbability S (U (run P q v j))=0)
    (yes : yesProbability S (U (run P p v j))=1) :
    Real.pi/2 ≤ |p-q| * action P.duration j := by
  have bound := QuantumReadout.projective_bias_bound S (x:=U (run P p v j)) (y:=U (run P q v j))
    (by rw [U.norm_map,run_norm,unit]) (by rw [U.norm_map,run_norm,unit])
  rw [U.inner_map_map,no,yes] at bound
  have vanish : ⟪run P p v j,run P q v j⟫_ℂ=0 := by
    apply norm_eq_zero.mp
    nlinarith only [bound,sq_nonneg ‖⟪run P p v j,run P q v j⟫_ℂ‖]
  simpa only [separation,vanish,Complex.zero_re,Real.arccos_zero] using accumulated_angle P p q v unit j

open ClauseFrontierSupportReadout.Occupancy (falseMass)
open TourSwitchClauseRouter.RareSector (formula)

/-- The time attained by the single Ramsey pulse is necessary on the same
physical inputs, even with multiple coherent controls and an ancilla. -/
theorem guarded_perfect_lower (n : ℕ) (P : Schedule W) (v : Register (W 0)) (unit : ‖v‖=1)
    (j : ℕ) (U : Register (W j)→ₗᵢ[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (no : yesProbability S (U (run P (falseMass (formula n false)) v j))=0)
    (yes : yesProbability S (U (run P (falseMass (formula n true)) v j))=1) :
    Real.pi*(2^(n+1)+1)/2 ≤ action P.duration j := by
  simp only [ClauseFrontierSupportReadout.Occupancy.Pair.mass,Bool.false_eq_true,↓reduceIte] at no yes
  let M:ℝ:=2^(n+1)+1
  have pos : 0<M := by dsimp [M]; positivity
  have lower:=perfect_time P (1/M) 0 v unit j U S no yes
  rw [sub_zero,abs_of_pos (one_div_pos.mpr pos)] at lower
  calc
    _ = (Real.pi/2)*M := by dsimp only [M]; ring
    _ ≤ ((1/M)*action P.duration j)*M := mul_le_mul_of_nonneg_right lower pos.le
    _ = _ := by field_simp

end
end PhysicalPnp.ClauseFrontierSupportPulse
