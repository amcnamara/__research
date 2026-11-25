import PhysicalPnp.FoldedPulseIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! Affine optics for a specified assignment. Running one chosen branch
at each stage defines an affine coordinate on the whole real line. Its
preimage of the unit interval is exactly the chosen assignment interval. -/
namespace PhysicalPnp.FoldedSAT.Pulse.Focus

open RobustRibbon (Interval)
open MeasureTheory
open private quarter_integral from PhysicalPnp.QuarterPulseIntegral

noncomputable section

def forward (b : Bool) (x : ℝ) : ℝ := if b then 4*(1-x) else 4*x
def slope (b : Bool) : ℝ := if b then -4 else 4

def coordinate : (n : ℕ) → (Fin n → Bool) → ℝ → ℝ
  | 0,_,x => x
  | n+1,s,x => coordinate n (s ∘ Fin.succ) (forward (s 0) x)

def gain : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0,_ => 1
  | n+1,s => gain n (s ∘ Fin.succ) * slope (s 0)

theorem forward_deriv (b : Bool) (x : ℝ) : HasDerivAt (forward b) (slope b) x := by
  cases b
  · simpa [forward,slope] using (hasDerivAt_id x).const_mul (4:ℝ)
  · simpa [forward,slope] using ((hasDerivAt_id x).const_sub (1:ℝ)).const_mul 4

theorem gradient (s : Fin n → Bool) (x : ℝ) :
    HasDerivAt (coordinate n s) (gain n s) x := by
  induction n generalizing x with
  | zero => exact hasDerivAt_id x
  | succ n ih => exact (ih (s ∘ Fin.succ) (forward (s 0) x)).comp x (forward_deriv _ x)

theorem smooth (s : Fin n → Bool) : ContDiff ℝ 1 (coordinate n s) := by
  induction n with
  | zero => exact contDiff_id
  | succ n ih =>
    have aff (b : Bool) : ContDiff ℝ 1 (forward b) := by
      cases b
      · exact contDiff_const.mul contDiff_id
      · exact contDiff_const.mul (contDiff_const.sub contDiff_id)
    exact (ih (s ∘ Fin.succ)).comp (aff (s 0))

theorem squared_gain (s : Fin n → Bool) : (gain n s)^2 = 16^n := by
  induction n with
  | zero => norm_num [gain]
  | succ n ih =>
    have squared : (slope (s 0))^2 = 16 := by cases s 0 <;> norm_num [slope]
    rw [gain,mul_pow,ih,squared,pow_succ]

theorem forward_pack (s : Fin n → Bool) (t : Interval) :
    coordinate n s (pack n s t).val = t.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coordinate,pack]
    have inverse' (b : Bool) (u : Interval) : forward b (branch b u).val = u.val := by
      cases b <;> simp [forward,branch] <;> ring
    rw [inverse',ih]

theorem pack_forward (s : Fin n → Bool) (x : ℝ) (inside : coordinate n s x ∈ Set.Icc 0 1) :
    (pack n s ⟨coordinate n s x,inside⟩).val = x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    let b := s 0
    let u : Interval := ⟨coordinate n (s ∘ Fin.succ) (forward b x),inside⟩
    have tail : (pack n (s ∘ Fin.succ) u).val = forward b x := ih _ _ _
    change (if b then 1-(pack n (s ∘ Fin.succ) u).val/4 else (pack n (s ∘ Fin.succ) u).val/4) = x
    rw [tail]
    cases b
    · change (4*x)/4 = x
      ring
    · change 1-4*(1-x)/4 = x
      ring

private theorem outside (s : Fin n → Bool) (x : ℝ) (off : x ≤ 0 ∨ 1 ≤ x) :
    coordinate n s x ≤ 0 ∨ 1 ≤ coordinate n s x := by
  induction n generalizing x with
  | zero => exact off
  | succ n ih =>
    rw [coordinate]
    apply ih
    rcases off with h | h <;> cases s 0 <;> simp only [forward,if_true,Bool.false_eq_true,if_false]
    all_goals first | exact Or.inl (by linarith) | exact Or.inr (by linarith)

theorem integral (s : Fin n → Bool) (f : ℝ → ℝ) (c : Continuous f)
    (off : ∀ x, x ≤ 0 ∨ 1 ≤ x → f x = 0) :
    (∫ x in (0:ℝ)..1, f (coordinate n s x)) = (∫ y in (0:ℝ)..1, f y)/4^n := by
  induction n with
  | zero => simp [coordinate]
  | succ n ih =>
    let tail := s ∘ Fin.succ
    let g (t : ℝ) := f (coordinate n tail t)
    have cont : Continuous g := c.comp (smooth tail).continuous
    have vanished (y : ℝ) (hy : 1 ≤ y) : g y = 0 := off _ (outside tail y (Or.inr hy))
    have quarter := quarter_integral g cont vanished
    change (∫ x in (0:ℝ)..1, g (forward (s 0) x)) = _
    have shrink : (∫ x in (0:ℝ)..1, g (forward (s 0) x)) = (∫ x in (0:ℝ)..1, g x)/4 := by
      cases s 0
      · exact quarter
      · change (∫ x in (0:ℝ)..1, g (4*(1-x))) = _
        rw [intervalIntegral.integral_comp_sub_left (fun t : ℝ => g (4*t)) 1]
        simpa using quarter
    rw [shrink,show (∫ x in (0:ℝ)..1, g x) = _ from ih tail,pow_succ,div_div]

end
end PhysicalPnp.FoldedSAT.Pulse.Focus
