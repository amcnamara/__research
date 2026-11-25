import PhysicalPnp.UnitIntervalKinetic

/-! A normalized compactly supported quartic on the middle half of the
unit interval. Squaring the positive part makes both shoulders C¹.
The mass and the integrated squared derivative are computed exactly. -/
namespace PhysicalPnp.UnitIntervalTrialSeed

open Set Filter MeasureTheory
noncomputable section

private def hinge (u : ℝ) := (max u 0)^2

private theorem hinge_derivative (u : ℝ) : HasDerivAt hinge (2*max u 0) u := by
  rcases lt_trichotomy u 0 with hu|rfl|hu
  · rw [max_eq_right hu.le,mul_zero]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hu] with y hy using (by simp [hinge,max_eq_right (le_of_lt (show y<0 from hy))])
  · simp only [le_refl,max_eq_left,mul_zero]
    have left : HasDerivWithinAt hinge 0 (Iic 0) 0 :=
      (hasDerivWithinAt_const (0:ℝ) (Iic 0) (0:ℝ)).congr_of_mem
        (fun x hx=>by simp [hinge,max_eq_right (show x≤0 from hx)]) (by simp)
    have right : HasDerivWithinAt hinge 0 (Ici 0) 0 := by
      have power : HasDerivWithinAt (fun x : ℝ=>x^2) 0 (Ici 0) 0 := by
        simpa using hasDerivWithinAt_pow 2 (0:ℝ) (Ici 0)
      exact power.congr_of_mem (fun x hx=>by rw [hinge,max_eq_left (show 0≤x from hx)]) (by simp)
    simpa only [Iic_union_Ici,hasDerivWithinAt_univ] using left.union right
  · rw [max_eq_left hu.le]
    have power : HasDerivAt (fun x : ℝ=>x^2) (2*u) u := by simpa using hasDerivAt_pow 2 u
    apply power.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hu] with y hy using (by rw [hinge,max_eq_left (le_of_lt (show 0<y from hy))])

private def coordinate (x : ℝ) := 4*x-2
private def cap (x : ℝ) := 1-(coordinate x)^2
private def scale : ℝ := Real.sqrt (315/64)

def amplitude (x : ℝ) : ℝ := scale*hinge (cap x)
private def velocity (x : ℝ) := -16*scale*coordinate x*max (cap x) 0

private theorem slope (x : ℝ) : HasDerivAt amplitude (velocity x) x := by
  have coord : HasDerivAt coordinate 4 x := by
    change HasDerivAt (fun y : ℝ=>4*y-2) 4 x
    simpa only [id_eq,mul_one] using (((hasDerivAt_id x).const_mul (4:ℝ)).sub_const 2)
  have quadratic := (coord.pow 2).const_sub 1
  have at_ := ((hinge_derivative (cap x)).comp x quadratic).const_mul scale
  convert at_ using 1
  simp [amplitude,velocity,cap,Function.comp_def]
  ring

private theorem velocity_eq : deriv amplitude=velocity := funext fun x=>(slope x).deriv

theorem smooth : ContDiff ℝ 1 amplitude := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x=>(slope x).differentiableAt,?_⟩
  rw [velocity_eq];unfold velocity cap coordinate;fun_prop

private theorem cap_outside (x : ℝ) (h : x≤1/4 ∨ 3/4≤x) : cap x≤0 := by
  rcases h with left|right
  · have l : coordinate x≤-1 := by unfold coordinate;linarith
    unfold cap
    nlinarith [mul_nonneg (show 0≤ -1-coordinate x by linarith) (show 0≤1-coordinate x by linarith)]
  · have r : 1≤coordinate x := by unfold coordinate;linarith
    unfold cap
    nlinarith [mul_nonneg (show 0≤coordinate x-1 by linarith) (show 0≤coordinate x+1 by linarith)]

private theorem cap_inside {x : ℝ} (h : x∈Icc (1/4 : ℝ) (3/4)) : 0≤cap x := by
  obtain ⟨left,right⟩:=h
  have bounds : -1≤coordinate x ∧ coordinate x≤1 := by unfold coordinate;constructor <;> linarith
  unfold cap
  nlinarith [mul_nonneg (sub_nonneg.mpr bounds.2) (show 0≤1+coordinate x by linarith [bounds.1])]

theorem zero_of_outside (x : ℝ) (h : x≤1/4 ∨ 3/4≤x) : amplitude x=0 := by
  simp [amplitude,hinge,max_eq_right (cap_outside x h)]

theorem support : Function.support amplitude⊆Ioo (1/4 : ℝ) (3/4) := by
  intro x hx
  by_contra! bad
  apply hx
  apply zero_of_outside
  by_cases left:x≤1/4
  · exact .inl left
  · right;by_contra! small;exact bad ⟨lt_of_not_ge left,small⟩

theorem closed_support : tsupport amplitude⊆Icc (1/4 : ℝ) (3/4) :=
  closure_minimal (support.trans Ioo_subset_Icc_self) isClosed_Icc

theorem deriv_zero_of_outside (x : ℝ) (h : x≤1/4 ∨ 3/4≤x) : deriv amplitude x=0 := by
  simp [velocity_eq,velocity,max_eq_right (cap_outside x h)]

theorem deriv_zero (x : ℝ) (h : x∉Ioo (0:ℝ) 1) : deriv amplitude x=0 := by
  apply deriv_zero_of_outside
  by_cases left:x≤1/4
  · exact .inl left
  · exact .inr (by by_contra! small;exact h ⟨by linarith,by linarith⟩)

private theorem restrict_integral (f : ℝ→ℝ) (cf : Continuous f)
    (vanishes : ∀x,x≤1/4 ∨ 3/4≤x→f x=0) :
    (∫x in (0:ℝ)..1,f x)=∫x in (1/4:ℝ)..3/4,f x := by
  have low : (∫x in (0:ℝ)..1/4,f x)=0 := by
    convert intervalIntegral.integral_congr (g:=fun _=>(0:ℝ)) (a:=0) (b:=1/4) (fun x hx=>?_ ) using 1
    · simp
    · rw [uIcc_of_le (by norm_num)] at hx;exact vanishes x (.inl hx.2)
  have high : (∫x in (3/4:ℝ)..1,f x)=0 := by
    convert intervalIntegral.integral_congr (g:=fun _=>(0:ℝ)) (a:=3/4) (b:=1) (fun x hx=>?_) using 1
    · simp
    · rw [uIcc_of_le (by norm_num)] at hx;exact vanishes x (.inr hx.1)
  rw [←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (μ:=volume) 0 (1/4))
    (cf.intervalIntegrable (1/4) 1),low,zero_add,
    ←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable (1/4) (3/4))
    (cf.intervalIntegrable (3/4) 1),high,add_zero]

private theorem rescale (f : ℝ→ℝ) :
    (∫x in (1/4:ℝ)..3/4,f (coordinate x))=(1/4:ℝ)*∫y in (-1:ℝ)..1,f y := by
  have h:=intervalIntegral.integral_comp_mul_add (a:=(1/4:ℝ)) (b:=(3/4:ℝ)) f (c:=4) (by norm_num) (-2)
  rw [show (4:ℝ)*(1/4)+(-2) = -1 by norm_num,show (4:ℝ)*(3/4)+(-2)=1 by norm_num] at h
  simpa only [coordinate,sub_eq_add_neg,smul_eq_mul,one_div] using h

private theorem scale_sq : scale^2=315/64 := Real.sq_sqrt (by norm_num)

private theorem mass_polynomial : (∫y in (-1:ℝ)..1,(1-y^2)^4)=256/315 := by
  let primitive := fun y : ℝ=> y-(4/3)*y^3+(6/5)*y^5-(4/7)*y^7+(1/9)*y^9
  have d (y : ℝ) : HasDerivAt primitive ((1-y^2)^4) y := by
    convert (((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).const_mul (4/3))).add
      ((hasDerivAt_pow 5 y).const_mul (6/5))).sub ((hasDerivAt_pow 7 y).const_mul (4/7))).add
      ((hasDerivAt_pow 9 y).const_mul (1/9))) using 1
    norm_num [primitive]
    ring
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(-1:ℝ)) (b:=1) (fun y _=>d y)
    (Continuous.intervalIntegrable (by fun_prop : Continuous (fun y : ℝ=>(1-y^2)^4)) _ _)
  norm_num [primitive] at integral ⊢
  exact integral

private theorem speed_polynomial : (∫y in (-1:ℝ)..1,y^2*(1-y^2)^2)=16/105 := by
  let primitive := fun y : ℝ=>(1/3)*y^3-(2/5)*y^5+(1/7)*y^7
  have d (y : ℝ) : HasDerivAt primitive (y^2*(1-y^2)^2) y := by
    convert ((((hasDerivAt_pow 3 y).const_mul (1/3)).sub ((hasDerivAt_pow 5 y).const_mul (2/5))).add
      ((hasDerivAt_pow 7 y).const_mul (1/7))) using 1
    norm_num [primitive]
    ring
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(-1:ℝ)) (b:=1) (fun y _=>d y)
    (Continuous.intervalIntegrable (by fun_prop : Continuous (fun y : ℝ=>y^2*(1-y^2)^2)) _ _)
  norm_num [primitive] at integral ⊢
  exact integral

theorem unit : (∫x in (0:ℝ)..1,‖amplitude x‖^2)=1 := by
  rw [restrict_integral _ (smooth.continuous.norm.pow 2) (fun x hx=>by rw [zero_of_outside x hx];norm_num)]
  have inside {x : ℝ} (hx : x∈uIcc (1/4:ℝ) (3/4)) :
      ‖amplitude x‖^2=scale^2*(1-coordinate x^2)^4 := by
    rw [uIcc_of_le (by norm_num)] at hx
    rw [Real.norm_eq_abs,sq_abs,amplitude,hinge,max_eq_left (cap_inside hx),cap]
    ring
  rw [intervalIntegral.integral_congr (fun _ hx=>inside hx),intervalIntegral.integral_const_mul,
    rescale (fun y=>(1-y^2)^4),mass_polynomial,scale_sq];norm_num

theorem kinetic : UnitIntervalKinetic.energy (deriv amplitude)=48 := by
  unfold UnitIntervalKinetic.energy
  rw [restrict_integral _ ((smooth.continuous_deriv le_rfl).norm.pow 2)
    (fun x hx=>by rw [deriv_zero_of_outside x hx];norm_num)]
  have inside {x : ℝ} (hx : x∈uIcc (1/4:ℝ) (3/4)) :
      ‖deriv amplitude x‖^2=(256*scale^2)*(coordinate x^2*(1-coordinate x^2)^2) := by
    rw [uIcc_of_le (by norm_num)] at hx
    rw [Real.norm_eq_abs,sq_abs,velocity_eq,velocity,max_eq_left (cap_inside hx),cap]
    ring
  rw [intervalIntegral.integral_congr (fun _ hx=>inside hx),intervalIntegral.integral_const_mul,
    rescale (fun y=>y^2*(1-y^2)^2),speed_polynomial,scale_sq];norm_num

theorem energy_le : UnitIntervalKinetic.energy (deriv amplitude)≤48 := kinetic.le

end
end PhysicalPnp.UnitIntervalTrialSeed
