import PhysicalPnp.FoldedPulseFocus
import PhysicalPnp.IntervalVariationalEnergy
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Moving a known wave packet into any selected witness interval.
Normalization is exact. The energy multiplies by 16 at every fold. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Focus

open RobustWitness (Formula)
open IntervalVariationalEnergy (State interaction)
open UnitIntervalKinetic (energy)
open Set

noncomputable section

def localize (s : Fin n → Bool) (f : ℝ → ℝ) (x : ℝ) : ℝ := 2^n*f (coordinate n s x)

private theorem square_scale (n : ℕ) : ((2:ℝ)^n)^2 = 4^n := by
  rw [←pow_mul,mul_comm,pow_mul]
  norm_num

theorem local_smooth (s : Fin n → Bool) {f : ℝ → ℝ} (cf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (localize s f) := contDiff_const.mul (cf.comp (smooth s))

theorem local_deriv (s : Fin n → Bool) {f : ℝ → ℝ} (cf : ContDiff ℝ 1 f) (x : ℝ) :
    deriv (localize s f) x = 2^n*(deriv f (coordinate n s x)*gain n s) :=
  (((cf.differentiable le_rfl _).hasDerivAt.comp x (gradient s x)).const_mul ((2:ℝ)^n)).deriv

theorem square_integral (s : Fin n → Bool) (f : ℝ → ℝ) (cf : Continuous f)
    (outside : ∀ t, t ≤ 0 ∨ 1 ≤ t → f t = 0) :
    (∫ x in (0:ℝ)..1, ‖localize s f x‖^2) = ∫ t in (0:ℝ)..1, ‖f t‖^2 := by
  have atPoint (x : ℝ) : ‖localize s f x‖^2 = 4^n * ‖f (coordinate n s x)‖^2 := by
    simp [localize,norm_mul,mul_pow,square_scale]
  have shrink := integral s (fun t => ‖f t‖^2) (cf.norm.pow 2)
    (fun t off => by simp [outside t off])
  simp_rw [atPoint]
  rw [intervalIntegral.integral_const_mul,shrink]
  field_simp

theorem local_energy (s : Fin n → Bool) {f : ℝ → ℝ} (cf : ContDiff ℝ 1 f)
    (outside : ∀ t, t ≤ 0 ∨ 1 ≤ t → deriv f t = 0) :
    energy (deriv (localize s f)) = 16^n * energy (deriv f) := by
  have atPoint (x : ℝ) :
      ‖deriv (localize s f) x‖^2 = 16^n * ‖localize s (deriv f) x‖^2 := by
    rw [local_deriv s cf,localize]
    simp only [Real.norm_eq_abs,sq_abs]
    rw [mul_pow,mul_pow,mul_pow,squared_gain]
    ring
  unfold energy
  simp_rw [atPoint]
  rw [intervalIntegral.integral_const_mul,square_integral _ _ (cf.continuous_deriv le_rfl) outside]

def Centered (f : ℝ → ℝ) := ∀ t, f t ≠ 0 → t ∈ Icc (1/4:ℝ) (3/4)

private theorem vanish {f : ℝ → ℝ} (center : Centered f) (t : ℝ) (off : t ≤ 0 ∨ 1 ≤ t) :
    f t = 0 := by
  by_contra h
  obtain ⟨lo,hi⟩ := center t h
  rcases off with h | h <;> linarith

theorem deriv_vanish {f : ℝ → ℝ} (center : Centered f) (t : ℝ) (off : t ≤ 0 ∨ 1 ≤ t) :
    deriv f t = 0 := by
  by_contra h
  have inside : tsupport f ⊆ Icc (1/4:ℝ) (3/4) :=
    closure_minimal (fun x hx => center x hx) isClosed_Icc
  obtain ⟨lo,hi⟩ := inside (support_deriv_subset h)
  rcases off with h | h <;> linarith

def chamberState (s : Fin n → Bool) (seed : State) (center : Centered seed.amplitude) : State :=
  ⟨localize s seed.amplitude,local_smooth s seed.smooth,
    (square_integral s _ seed.smooth.continuous (vanish center)).trans seed.normalized⟩

/-- The same localized wave detects precisely the Boolean value at its
specified word, even when other chambers contain arbitrarily many models. -/
theorem chamber_response (F : Formula n) (s : Fin n → Bool) (seed : State) (center : Centered seed.amplitude) :
    interaction (value F) (chamberState s seed center) =
      if F.eval s then ∫ t in (0:ℝ)..1, height t*‖seed.amplitude t‖^2 else 0 := by
  let g (t : ℝ) := (if F.eval s then height t else 0)*‖seed.amplitude t‖^2
  have ct : Continuous (height (K:=ℝ)) := QuarterPulse.continuous_tent
  have cg : Continuous g := by
    unfold g
    split
    · exact ct.mul (seed.smooth.continuous.norm.pow 2)
    · exact continuous_const.mul (seed.smooth.continuous.norm.pow 2)
  have each (x : ℝ) :
      value F x*‖localize s seed.amplitude x‖^2 = 4^n*g (coordinate n s x) := by
    let t := coordinate n s x
    change value F x * ‖2^n*seed.amplitude t‖^2 = 4^n*g t
    rw [norm_mul,mul_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^n),square_scale]
    by_cases off : seed.amplitude t = 0
    · simp [g,off]
    · obtain ⟨lo,hi⟩ := center _ off
      have ht : t ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
      have read := on_pack F s ⟨t,ht⟩
      rw [show (pack n s ⟨t,ht⟩).val = x from pack_forward s x ht] at read
      change value F x = if F.eval s then height t else 0 at read
      rw [read]
      unfold g
      ring
  change (∫ x in (0:ℝ)..1, value F x*‖localize s seed.amplitude x‖^2) = _
  simp_rw [each]
  rw [intervalIntegral.integral_const_mul,integral s g cg (fun t off => by simp [g,vanish center t off])]
  cases h : F.eval s <;> simp [g,h]
  field_simp

/-- The packet can be centered given the satisfying assignment.
The wave's coupling to that assignment's potential is at least one half. -/
theorem chamber_coupling (F : Formula n) (s : Fin n → Bool) (yes : F.eval s = true)
    (seed : State) (center : Centered seed.amplitude) :
    1/2 ≤ interaction (value F) (chamberState s seed center) := by
  let u := chamberState s seed center
  have cd := (u.smooth.continuous.norm.pow 2).intervalIntegrable (μ:=MeasureTheory.volume) 0 1
  calc
    (1/2:ℝ) = ∫ x in (0:ℝ)..1, (1/2:ℝ)*‖u.amplitude x‖^2 := by
      rw [intervalIntegral.integral_const_mul,u.normalized,mul_one]
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on zero_le_one (cd.const_mul _)
        (((continuous_value F).mul (u.smooth.continuous.norm.pow 2)).intervalIntegrable _ _)
      intro x _
      let t := coordinate n s x
      by_cases off : seed.amplitude t = 0
      · change 1/2 * ‖2^n*seed.amplitude t‖^2 ≤ value F x * ‖2^n*seed.amplitude t‖^2
        simp [off]
      · obtain ⟨lo,hi⟩ := center t off
        have inside : t ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
        have read := on_pack F s ⟨t,inside⟩
        rw [show (pack n s ⟨t,inside⟩).val = x from pack_forward s x inside,yes,if_pos rfl] at read
        have tent : (1/2:ℝ) ≤ height t :=
          (le_min (by linarith) (by linarith)).trans (le_max_right ..)
        exact mul_le_mul_of_nonneg_right (read ▸ tent) (sq_nonneg _)

end
end PhysicalPnp.FoldedSAT.Pulse.Focus
