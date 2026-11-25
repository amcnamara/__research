import PhysicalPnp.FoldedSATResolution
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Set.Infinite

/-! Even an arbitrary selector among a finite list of affine formulas
needs a distinct line for each live chamber. This also bounds any exact
piecewise-affine mesh that evaluates the folded field along its first axis. -/

namespace PhysicalPnp.FoldedSAT.Affine

open RobustWitness (Formula)
open RobustRibbon (Interval mix)

noncomputable section

private def start : Interval := ⟨0,by norm_num⟩
private def finish : Interval := ⟨1,by norm_num⟩
private def mid : Interval := ⟨1/2,by norm_num⟩
private def offset (s : Fin n → Bool) : ℝ := (pack n s start).val
private def span (s : Fin n → Bool) : ℝ := (pack n s finish).val-offset s

private theorem coordinate (s : Fin n → Bool) (t : Interval) :
    (pack n s t).val = offset s + span s*t.val := by
  have mixed : mix start finish t = t := Subtype.ext (by simp [mix,start,finish])
  have eq := affine_chamber s start finish t
  rw [mixed] at eq
  rw [← eq]
  change (1-t.val)*(pack n s start).val+t.val*(pack n s finish).val = _
  unfold span offset
  ring

private theorem line_for_model (F : Formula n) (s : Fin n → Bool) (yes : F.eval s = true)
    (a b : Fin m → ℝ) (covers : ∀ x : Interval, ∃ j, signal F x.val = a j*x.val+b j) :
    ∃ j, a j ≠ 0 ∧ a j*(pack n s mid).val + b j = 0 := by
  classical
  letI : Infinite Interval := Set.Icc.infinite (zero_lt_one : (0:ℝ)<1)
  have hit (t : Interval) := covers (pack n s t)
  choose pick h using hit
  obtain ⟨u,v,different,same⟩ := Finite.exists_ne_map_eq_of_infinite pick
  let j := pick u
  have A : 2*u.val-1 = a j*(offset s+span s*u.val)+b j := by
    have hu := h u
    rw [live F s yes, coordinate] at hu
    exact hu
  have B : 2*v.val-1 = a j*(offset s+span s*v.val)+b j := by
    have hv := h v
    rw [live F s yes, coordinate, ←same] at hv
    exact hv
  have diff : (a j*span s-2)*(u.val-v.val) = 0 := by linear_combination B - A
  have coeff := eq_of_sub_eq_zero ((mul_eq_zero.mp diff).resolve_right
    (sub_ne_zero.mpr (fun e => different (Subtype.ext e))))
  refine ⟨j,?_,?_⟩
  · intro zero
    rw [zero,zero_mul] at coeff
    norm_num at coeff
  · rw [coordinate]
    change a j*(offset s+span s*(1/2))+b j=0
    linear_combination -A + ((1/2:ℝ)-u.val)*coeff

/-- The selector may depend arbitrarily on the input. Only the number of
distinct affine formulas available to that selector is counted. -/
theorem model_count (F : Formula n) {m : ℕ} (a b : Fin m → ℝ)
    (covers : ∀ x : Interval, ∃ j, signal F x.val = a j*x.val + b j) :
    Fintype.card {s : Fin n → Bool // F.eval s = true} ≤ m := by
  classical
  have hit (s : {s : Fin n → Bool // F.eval s = true}) := line_for_model F s.val s.2 a b covers
  choose assign h using hit
  have injective : Function.Injective assign := by
    intro s t same
    have x := (h s).2
    have y := (h t).2
    rw [←same] at y
    apply Subtype.ext
    apply disjoint (a:=mid) (b:=mid)
    apply Subtype.ext
    apply mul_left_cancel₀ (h s).1
    linarith
  simpa using Fintype.card_le_of_injective assign injective

end
end PhysicalPnp.FoldedSAT.Affine
