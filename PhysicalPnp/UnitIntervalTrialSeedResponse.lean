import PhysicalPnp.UnitIntervalTrialSeed
import PhysicalPnp.FoldedPulse

/-! Exact overlap of the normalized quartic trial state with the triangular
pulse. In the centered coordinate u=4t−2, the extra integral needed after
normalization is the absolute first moment of (1−u²)⁴. -/
namespace PhysicalPnp.UnitIntervalTrialSeed

open Set MeasureTheory
open FoldedSAT.Pulse (height)
open private coordinate cap scale hinge cap_inside restrict_integral rescale scale_sq mass_polynomial
  from PhysicalPnp.UnitIntervalTrialSeed

private theorem height_inside {t : ℝ} (h : t∈Icc (1/4:ℝ) (3/4)) :
    height t=1-|coordinate t|/2 := by
  obtain ⟨lo,hi⟩:=h
  unfold height coordinate
  by_cases left:t≤1/2
  · rw [min_eq_left (by linarith),max_eq_right (by linarith),abs_of_nonpos (by linarith)];ring
  · rw [min_eq_right (by linarith),max_eq_right (by linarith),abs_of_nonneg (by linarith)];ring

private theorem first_moment (a b : ℝ) :
    (∫u in a..b,u*(1-u^2)^4)=(-(1-b^2)^5+(1-a^2)^5)/10 := by
  let primitive:=fun u : ℝ=>(-1/10)*(1-u^2)^5
  have d (u : ℝ) : HasDerivAt primitive (u*(1-u^2)^4) u := by
    convert (((hasDerivAt_pow 2 u).const_sub 1).pow 5).const_mul (-1/10) using 1
    norm_num
    ring
  have result:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=a) (b:=b) (fun u _=>d u)
    (Continuous.intervalIntegrable (by fun_prop : Continuous (fun u : ℝ=>u*(1-u^2)^4)) _ _)
  rw [result];unfold primitive;ring

private theorem absolute_moment : (∫u in (-1:ℝ)..1,|u| * (1-u^2)^4)=1/5 := by
  have cont : Continuous (fun u : ℝ=>|u| * (1-u^2)^4) := by fun_prop
  have left : (∫u in (-1:ℝ)..0,|u| * (1-u^2)^4) = -(∫u in (-1:ℝ)..0,u*(1-u^2)^4) := by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (by norm_num)] at hu
    simp only [abs_of_nonpos hu.2,neg_mul]
  have right : (∫u in (0:ℝ)..1,|u| * (1-u^2)^4) = ∫u in (0:ℝ)..1,u*(1-u^2)^4 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    simp only [abs_of_nonneg hu.1]
  rw [←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (μ:=volume) (-1) 0)
    (cont.intervalIntegrable 0 1),left,right,first_moment,first_moment]
  norm_num

private theorem weighted_polynomial :
    (∫u in (-1:ℝ)..1,(1-|u|/2)*(1-u^2)^4)=256/315-(1/2)*(1/5) := by
  have mass : Continuous (fun u : ℝ=>(1-u^2)^4) := by fun_prop
  have moment : Continuous (fun u : ℝ=>(1/2)*(|u| * (1-u^2)^4)) := by fun_prop
  have expand (u : ℝ) : (1-|u|/2)*(1-u^2)^4=(1-u^2)^4-(1/2)*(|u| * (1-u^2)^4) := by ring
  simp_rw [expand]
  rw [intervalIntegral.integral_sub (mass.intervalIntegrable ..) (moment.intervalIntegrable ..),
    intervalIntegral.integral_const_mul,mass_polynomial,absolute_moment]

/-- The Born probability density of the trial state integrates the
unit-height triangular pulse to exactly 449/512. -/
theorem response : (∫t in (0:ℝ)..1,height t*‖amplitude t‖^2)=449/512 := by
  have cont : Continuous (height (K:=ℝ)) := by unfold height;fun_prop
  rw [restrict_integral _ (cont.mul (smooth.continuous.norm.pow 2)) (fun t ht=>by rw [zero_of_outside t ht];norm_num)]
  have inside {t : ℝ} (ht : t∈uIcc (1/4:ℝ) (3/4)) :
      height t*‖amplitude t‖^2=scale^2*((1-|coordinate t|/2)*(1-coordinate t^2)^4) := by
    rw [uIcc_of_le (by norm_num)] at ht
    rw [height_inside ht,Real.norm_eq_abs,sq_abs,amplitude,hinge,max_eq_left (cap_inside ht),cap]
    ring
  rw [intervalIntegral.integral_congr (fun _ ht=>inside ht),intervalIntegral.integral_const_mul,
    rescale (fun u=>(1-|u|/2)*(1-u^2)^4),weighted_polynomial,scale_sq]
  norm_num

end PhysicalPnp.UnitIntervalTrialSeed
