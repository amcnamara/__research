import PhysicalPnp.QuarterPulseIntegral
import PhysicalPnp.UnitIntervalKinetic

/-! A triangular well at height threshold one half. A real amplitude zero
at its center can draw positive potential only within a quarter-width on
each side. The interval derivative energy is charged separately on the
two halves. No normalization or endpoint condition is used. -/

namespace PhysicalPnp.FoldedSAT.Pulse.Nodes

open MeasureTheory Set
open QuarterPulse (tent)

noncomputable section

def excess (V : ℝ→ℝ) (κ : ℝ) (f : ℝ→ℝ) (x : ℝ) :=
  (V x-1/2)*(f x)^2-κ*(deriv f x)^2

theorem continuous_excess {V f : ℝ→ℝ} (cv : Continuous V) (κ : ℝ) (smooth : ContDiff ℝ 1 f) :
    Continuous (excess V κ f) :=
  ((cv.sub continuous_const).mul (smooth.continuous.pow 2)).sub
    (continuous_const.mul ((smooth.continuous_deriv le_rfl).pow 2))

/-- The finite-interval derivative estimate follows by integrating the
square of the derivative minus its mean and applying the fundamental theorem. -/
theorem displacement (f : ℝ→ℝ) (smooth : ContDiff ℝ 1 f) {a b : ℝ} (ab : a≤b) :
    (f b-f a)^2 ≤ (b-a)*(∫x in a..b,(deriv f x)^2) := by
  rcases eq_or_lt_of_le ab with rfl|strict
  · simp
  let d:=b-a
  let delta:=f b-f a
  have pos : 0<d:=sub_pos.mpr strict
  have cd:=smooth.continuous_deriv le_rfl
  have fundamental : (∫ t in a..b,deriv f t)=delta :=
    intervalIntegral.integral_deriv_eq_sub (fun t _=>(smooth.differentiable le_rfl) t)
      (cd.intervalIntegrable _ _)
  have square (x : ℝ) : (d*deriv f x-delta)^2=
      d^2*(deriv f x)^2-(2*d*delta)*deriv f x+delta^2 := by ring
  have nn:=intervalIntegral.integral_nonneg_of_forall (μ:=volume) strict.le
    (fun x=>sq_nonneg (d*deriv f x-delta))
  simp_rw [square] at nn
  rw [intervalIntegral.integral_add
      (((cd.pow 2).intervalIntegrable a b).const_mul _ |>.sub ((cd.intervalIntegrable a b).const_mul _))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (((cd.pow 2).intervalIntegrable a b).const_mul _)
      ((cd.intervalIntegrable a b).const_mul _),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,smul_eq_mul,fundamental] at nn
  change 0 ≤ d^2*(∫x in a..b,(deriv f x)^2)-2*d*delta*delta+d*delta^2 at nn
  exact le_of_mul_le_mul_left (show d*delta^2≤d*(d*(∫x in a..b,(deriv f x)^2)) by nlinarith only [nn]) pos

private theorem coefficient :
    (∫x in (1/2:ℝ)..3/4, (2*(1-x)-1/2)*(x-1/2))=1/192 := by
  let primitive (x : ℝ):= (-2/3)*x^3+(5/4)*x^2-(3/4)*x
  have differential (x : ℝ) : HasDerivAt primitive ((2*(1-x)-1/2)*(x-1/2)) x := by
    convert (((((hasDerivAt_id x).pow 3).const_mul (-2/3)).add
      (((hasDerivAt_id x).pow 2).const_mul (5/4))).sub
      ((hasDerivAt_id x).const_mul (3/4))) using 1
    simp only [id_eq]
    ring
  have h:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(1/2:ℝ)) (b:=3/4) (fun t _=>differential t)
    (show IntervalIntegrable _ volume _ _ from (by fun_prop : Continuous
      (fun x : ℝ=>(2*(1-x)-1/2)*(x-1/2))).intervalIntegrable _ _)
  norm_num [primitive] at h ⊢
  exact h

private theorem right_half (f : ℝ→ℝ) (smooth : ContDiff ℝ 1 f) (zero : f (1/2)=0) :
    (∫x in (1/2:ℝ)..1,excess tent (1/192) f x)≤0 := by
  let potential (x : ℝ):=(tent x-1/2)*(f x)^2
  let square (x : ℝ):=(deriv f x)^2
  let E:=∫x in (1/2:ℝ)..1,square x
  have cp : Continuous potential := (QuarterPulse.continuous_tent.sub continuous_const).mul (smooth.continuous.pow 2)
  have cs : Continuous square := (smooth.continuous_deriv le_rfl).pow 2
  have point {x : ℝ} (lo : 1/2≤x) (hi : x≤3/4) :
      potential x≤(2*(1-x)-1/2)*(x-1/2)*E := by
    have small : (∫t in (1/2:ℝ)..x,square t)≤E :=
      intervalIntegral.integral_mono_interval le_rfl lo (by linarith)
        (Filter.Eventually.of_forall (fun t=>sq_nonneg (deriv f t))) (cs.intervalIntegrable _ _)
    have deltaBound := displacement f smooth lo
    rw [zero,sub_zero] at deltaBound
    have bound:=(deltaBound.trans (mul_le_mul_of_nonneg_left small (sub_nonneg.mpr lo)))
    have good : 0≤2*(1-x)-1/2:=by linarith
    unfold potential
    rw [QuarterPulse.tent_right lo (by linarith),mul_assoc _ _ E]
    exact mul_le_mul_of_nonneg_left bound good
  have core : (∫x in (1/2:ℝ)..3/4,potential x)≤(1/192)*E := by
    have h:=intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/2:ℝ)≤3/4)
      (cp.intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun x : ℝ=>(2*(1-x)-1/2)*(x-1/2)*E)).intervalIntegrable _ _)
      (fun x hx=>point hx.1 hx.2)
    rwa [intervalIntegral.integral_mul_const,coefficient] at h
  have outside : (∫x in (3/4:ℝ)..1,potential x)≤0 := by
    have h:=intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (3/4:ℝ)≤1)
      (cp.intervalIntegrable _ _) (intervalIntegrable_const (c:=(0:ℝ))) (fun x hx=>show potential x≤0 by
        unfold potential
        rw [QuarterPulse.tent_right (by linarith [hx.1]) hx.2]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hx.1]) (sq_nonneg _))
    simpa only [intervalIntegral.integral_zero] using h
  have split:=intervalIntegral.integral_add_adjacent_intervals
    (cp.intervalIntegrable (μ:=volume) (1/2) (3/4)) (cp.intervalIntegrable (3/4) 1)
  change (∫x in (1/2:ℝ)..1,potential x-(1/192)*square x)≤0
  rw [intervalIntegral.integral_sub (cp.intervalIntegrable _ _) ((cs.intervalIntegrable _ _).const_mul _),
    intervalIntegral.integral_const_mul,←split]
  change _ + _ - (1/192)*E≤0
  linarith

theorem tent_bound (f : ℝ→ℝ) (smooth : ContDiff ℝ 1 f) (zero : f (1/2)=0) :
    (∫x in (0:ℝ)..1,excess tent (1/192) f x)≤0 := by
  let reflected (x : ℝ):=f (1-x)
  have smooth' : ContDiff ℝ 1 reflected:=smooth.comp (contDiff_const.sub contDiff_id)
  have node : reflected (1/2)=0:=by
    change f (1-1/2)=0
    rwa [show (1:ℝ)-1/2=1/2 by norm_num]
  have velocity (x : ℝ) : deriv reflected x= -deriv f (1-x) := by
    have h:=((smooth.differentiable le_rfl (1-x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub 1)).deriv
    simpa [reflected,Function.comp_def] using h
  have reversed (x : ℝ) : excess tent (1/192) reflected x=excess tent (1/192) f (1-x) := by
    have t : tent (1-x)=tent x:= by simp [tent,min_comm]
    unfold excess
    rw [t,velocity]
    simp [reflected]
  have left:=right_half reflected smooth' node
  simp_rw [reversed] at left
  rw [intervalIntegral.integral_comp_sub_left] at left
  norm_num at left
  have right:=right_half f smooth zero
  have ce:=continuous_excess QuarterPulse.continuous_tent (1/192) smooth
  rw [←intervalIntegral.integral_add_adjacent_intervals
    (ce.intervalIntegrable 0 (1/2)) (ce.intervalIntegrable (1/2) 1)]
  linarith

end
end PhysicalPnp.FoldedSAT.Pulse.Nodes
