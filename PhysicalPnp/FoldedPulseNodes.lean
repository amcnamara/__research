import PhysicalPnp.FoldedPulseNodesTent
import PhysicalPnp.FoldedPulseIntegral
import PhysicalPnp.FoldedSATEvaluatorCertificate

/-! For a C¹ real amplitude vanishing at every satisfying chamber midpoint,
the above-threshold potential is bounded by a quarter-fold-scaled kinetic
energy. In the recursive estimate, the left and right derivative energies
are integrated over disjoint quarters. The middle gap has nonpositive
excess. -/

namespace PhysicalPnp.FoldedSAT.Pulse

open MeasureTheory Set
open QuarterPulse (pulse child)
open Evaluator.Certificate (midpoint)
open RobustWitness (Formula)
noncomputable section
namespace Nodes

private def penalty (n : ℕ) : ℝ := (1/192)/16^n
private def back (b : Bool) (x : ℝ) := if b then 1-x/4 else x/4
private def slope (b : Bool) : ℝ := if b then -1/4 else 1/4
private def leftEnd (b : Bool) : ℝ := if b then 3/4 else 0
private def rightEnd (b : Bool) : ℝ := if b then 1 else 1/4

private theorem back_smooth (b : Bool) : ContDiff ℝ 1 (back b) := by
  cases b with
  | false => exact contDiff_id.div_const 4
  | true => exact contDiff_const.sub (contDiff_id.div_const 4)

private theorem back_deriv (b : Bool) (x : ℝ) : HasDerivAt (back b) (slope b) x := by
  cases b with
  | false => exact (hasDerivAt_id x).div_const 4
  | true => simpa [back,slope,neg_div] using (((hasDerivAt_id x).div_const 4).const_sub (1:ℝ))

private theorem rescale (b : Bool) (G : ℝ→ℝ) :
    (∫x in (0:ℝ)..1,G (back b x))=4*(∫x in leftEnd b..rightEnd b,G x) := by
  cases b with
  | false =>
    change (∫x in (0:ℝ)..1,G (x/4))=_
    rw [intervalIntegral.integral_comp_div G (by norm_num : (4:ℝ)≠0)]
    simp [smul_eq_mul,leftEnd,rightEnd]
  | true =>
    change (∫x in (0:ℝ)..1,G (1-x/4))=_
    rw [intervalIntegral.integral_comp_sub_div G (by norm_num : (4:ℝ)≠0)]
    norm_num [smul_eq_mul,leftEnd,rightEnd]

private theorem child_value (b : Bool) (live : QuarterPulse.Assignment (n+1)→Bool)
    {t : ℝ} (inside : t∈Icc 0 1) : pulse (n+1) live (back b t)=pulse n (child live b) t := by
  cases b with
  | false =>
    change pulse (n+1) live (t/4)=_
    rw [QuarterPulse.left n live (by linarith [inside.2]),show 4*(t/4)=t by ring]
  | true =>
    change pulse (n+1) live (1-t/4)=_
    rw [QuarterPulse.right n live (by linarith [inside.2]),show 4*(1-(1-t/4))=t by ring]

private theorem child_excess (b : Bool) (live : QuarterPulse.Assignment (n+1)→Bool)
    {f : ℝ→ℝ} (smooth : ContDiff ℝ 1 f) {t : ℝ} (inside : t∈Icc 0 1) :
    excess (pulse n (child live b)) (penalty n) (f∘back b) t =
      excess (pulse (n+1) live) (penalty (n+1)) f (back b t) := by
  have gradient := ((smooth.differentiable le_rfl (back b t)).hasDerivAt.comp t (back_deriv b t)).deriv
  simp only [excess,Function.comp_apply,child_value b live inside,gradient,penalty,pow_succ]
  cases b <;> simp only [slope,↓reduceIte,Bool.false_eq_true] <;> ring

theorem tree_bound (n : ℕ) (live : QuarterPulse.Assignment n→Bool) (f : ℝ→ℝ)
    (smooth : ContDiff ℝ 1 f) (nodes : ∀s, live s=true → f (pack n s midpoint).val=0) :
    (∫x in (0:ℝ)..1,excess (pulse n live) ((1/192)/16^n) f x)≤0 := by
  change (∫x in (0:ℝ)..1,excess (pulse n live) (penalty n) f x)≤0
  induction n generalizing f with
  | zero =>
    cases yes:live Fin.elim0 with
    | true =>
      have ident : pulse 0 live=QuarterPulse.tent:=by funext x;simp [QuarterPulse.zero_eq,yes]
      rw [ident]
      simpa [penalty] using tent_bound f smooth (nodes Fin.elim0 yes)
    | false =>
      have no : ∀x,excess (pulse 0 live) (penalty 0) f x ≤ (0:ℝ) := by
        intro x
        simp only [excess,QuarterPulse.zero_eq,yes,Bool.false_eq_true,if_false,zero_sub]
        have nonneg : 0≤penalty 0 := by norm_num [penalty]
        nlinarith only [sq_nonneg (f x),mul_nonneg nonneg (sq_nonneg (deriv f x))]
      simpa only [intervalIntegral.integral_zero] using intervalIntegral.integral_mono_on
        (μ:=volume) zero_le_one ((continuous_excess (QuarterPulse.continuous_pulse ..) _ smooth).intervalIntegrable 0 1)
          (intervalIntegrable_const (c:=(0:ℝ))) (fun x _=>no x)
  | succ n ih =>
    let G:=excess (pulse (n+1) live) (penalty (n+1)) f
    have cg : Continuous G:=continuous_excess (QuarterPulse.continuous_pulse ..) _ smooth
    have side (b : Bool) : (∫x in leftEnd b..rightEnd b,G x)≤0 := by
      have ns (s : Fin n→Bool) (hit : child live b s=true) :
          (f∘back b) (pack n s midpoint).val=0 := by
        have h:=nodes (Fin.cons b s) hit
        simpa [pack,branch,Function.comp_def,back] using h
      have bound:=ih (child live b) (f∘back b) (smooth.comp (back_smooth b)) ns
      have same : (∫x in (0:ℝ)..1,excess (pulse n (child live b)) (penalty n) (f∘back b) x)=
          ∫x in (0:ℝ)..1,G (back b x) := by
        apply intervalIntegral.integral_congr
        intro x hx
        exact child_excess b live smooth (by simpa only [uIcc_of_le zero_le_one] using hx)
      rw [same,rescale] at bound
      linarith
    have middle : (∫x in (1/4:ℝ)..3/4,G x)≤0 := by
      have nonneg : 0≤penalty (n+1) := by unfold penalty;positivity
      have h:=intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (1/4:ℝ)≤3/4)
        (cg.intervalIntegrable _ _) (intervalIntegrable_const (c:=(0:ℝ))) (fun x hx=>show G x≤0 by
          unfold G excess
          rw [QuarterPulse.gap n live hx.1 hx.2,zero_sub]
          nlinarith only [sq_nonneg (f x),mul_nonneg nonneg (sq_nonneg (deriv f x))])
      simpa only [intervalIntegral.integral_zero] using h
    have left : (∫x in (0:ℝ)..1/4,G x)≤0:=side false
    have right : (∫x in (3/4:ℝ)..1,G x)≤0:=side true
    have first:=intervalIntegral.integral_add_adjacent_intervals
      (cg.intervalIntegrable (μ:=volume) 0 (1/4)) (cg.intervalIntegrable (1/4) (3/4))
    have second:=intervalIntegral.integral_add_adjacent_intervals
      (cg.intervalIntegrable (μ:=volume) 0 (3/4)) (cg.intervalIntegrable (3/4) 1)
    change (∫x in (0:ℝ)..1,G x)≤0
    linarith

end Nodes

/-- Vanishing at one point of each live chamber bounds the quadratic
form for every amplitude, with free outer endpoints. -/
theorem node_bound (F : Formula n) (f : ℝ→ℝ) (smooth : ContDiff ℝ 1 f)
    (nodes : ∀s, F.eval s=true → f (pack n s midpoint).val=0) :
    (∫x in (0:ℝ)..1,(value F x-1/2)*‖f x‖^2) ≤
      ((1/192:ℝ)/16^n)*UnitIntervalKinetic.energy (deriv f) := by
  let V:=pulse n (fun s=>F.eval s)
  let κ:=(1/192:ℝ)/16^n
  have eq : (∫x in (0:ℝ)..1,(value F x-1/2)*‖f x‖^2)=
      ∫x in (0:ℝ)..1,(V x-1/2)*(f x)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    change (value F x-1/2)*‖f x‖^2=(V x-1/2)*(f x)^2
    have on : value F x=V x:=eq_tree F ⟨x,by simpa only [uIcc_of_le zero_le_one] using hx⟩
    rw [on,Real.norm_eq_abs,sq_abs]
  have bound:=Nodes.tree_bound n (fun s=>F.eval s) f smooth nodes
  change (∫x in (0:ℝ)..1,(V x-1/2)*(f x)^2-κ*(deriv f x)^2)≤0 at bound
  have cv : Continuous V:=QuarterPulse.continuous_pulse ..
  rw [intervalIntegral.integral_sub (((cv.sub continuous_const).mul (smooth.continuous.pow 2)).intervalIntegrable _ _)
    (((smooth.continuous_deriv le_rfl).pow 2).intervalIntegrable _ _ |>.const_mul _),
    intervalIntegral.integral_const_mul] at bound
  rw [eq,UnitIntervalKinetic.energy]
  simp only [Real.norm_eq_abs,sq_abs]
  exact sub_nonpos.mp bound

/-- A strict excess above the kinetic cutoff requires a nonzero sample at
a satisfying midpoint. The statement is homogeneous in the amplitude. -/
theorem above_forces_node (F : Formula n) (f : ℝ→ℝ) (smooth : ContDiff ℝ 1 f)
    {κ : ℝ} (calibration : ((1/192:ℝ)/16^n)≤κ)
    (above : κ*UnitIntervalKinetic.energy (deriv f) <
      ∫x in (0:ℝ)..1,(value F x-1/2)*‖f x‖^2) :
    ∃s,F.eval s=true ∧ f (pack n s midpoint).val≠0 := by
  by_contra! missing
  exact (not_lt_of_ge ((node_bound F f smooth missing).trans
    (mul_le_mul_of_nonneg_right calibration (UnitIntervalKinetic.energy_nonneg _)))) above

end
end PhysicalPnp.FoldedSAT.Pulse
