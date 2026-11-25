import PhysicalPnp.RobustRibbon
import Mathlib.Tactic.NormNum

/-! Four rational triangular pulses on one axis. The data and the request
each control two pulses inside their own half of the interval. -/

namespace PhysicalPnp.RobustRibbon

open CubeFaceZero

def hat (c : ℝ) (t : Interval) : ℝ := max 0 (1 - |8 * t.val - c|)

private theorem continuous_hat (c : ℝ) : Continuous (hat c) := by
  exact continuous_const.max (continuous_const.sub
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).abs))

def pulse (b : Bool) (c : ℝ) (t : Interval) : ℝ := if b then hat c t else 0

@[simp] theorem pulse_false (c : ℝ) (t : Interval) : pulse false c t = 0 := rfl

private theorem continuous_pulse (b : Bool) (c : ℝ) : Continuous (pulse b c) := by
  cases b
  · exact continuous_const
  · exact continuous_hat c

theorem nonneg_pulse (b : Bool) (c : ℝ) (t : Interval) : 0 ≤ pulse b c t := by
  cases b
  · exact le_rfl
  · exact le_max_left ..

def signal (ln lp rn rp : Bool) (t : Interval) : ℝ :=
  max (pulse lp 3 t) (pulse rp 7 t) - max (pulse ln 1 t) (pulse rn 5 t)

theorem continuous_signal (ln lp rn rp : Bool) : Continuous (signal ln lp rn rp) :=
  ((continuous_pulse lp 3).max (continuous_pulse rp 7)).sub
    ((continuous_pulse ln 1).max (continuous_pulse rn 5))

private noncomputable def knot (j : Fin 9) : Interval :=
  ⟨j.val / 8, by
    have bound : (j.val : ℝ) ≤ 8 := by exact_mod_cast (by omega : j.val ≤ 8)
    exact ⟨by positivity, by linarith⟩⟩

private theorem samples (ln lp rn rp : Bool) :
    signal ln lp rn rp (knot 1) = (if ln then -1 else 0) ∧
    signal ln lp rn rp (knot 3) = (if lp then 1 else 0) ∧
    signal ln lp rn rp (knot 5) = (if rn then -1 else 0) ∧
    signal ln lp rn rp (knot 7) = (if rp then 1 else 0) := by
  have three : (3 : Fin 9).val = 3 := rfl
  have five : (5 : Fin 9).val = 5 := rfl
  have seven : (7 : Fin 9).val = 7 := rfl
  unfold signal pulse hat knot
  norm_num [three, five, seven]
  all_goals cases ln <;> cases lp <;> cases rn <;> cases rp <;> norm_num

theorem negative_extreme (ln lp rn rp : Bool) :
    (∃ t, signal ln lp rn rp t ≤ -1) ↔ ln = true ∨ rn = true := by
  constructor
  · rintro ⟨t, reaches⟩
    by_contra! missing
    simp only [Bool.not_eq_true] at missing
    have pos : 0 ≤ max (pulse lp 3 t) (pulse rp 7 t) :=
      (nonneg_pulse lp 3 t).trans (le_max_left ..)
    simp only [signal, missing.1, missing.2, pulse_false, max_self, sub_zero] at reaches
    linarith
  · rintro (left | right)
    · exact ⟨knot 1, le_of_eq (by simpa [left] using (samples ln lp rn rp).1)⟩
    · exact ⟨knot 5, le_of_eq (by simpa [right] using (samples ln lp rn rp).2.2.1)⟩

theorem positive_extreme (ln lp rn rp : Bool) :
    (∃ t, 1 ≤ signal ln lp rn rp t) ↔ lp = true ∨ rp = true := by
  constructor
  · rintro ⟨t, reaches⟩
    by_contra! missing
    simp only [Bool.not_eq_true] at missing
    have nonneg : 0 ≤ max (pulse ln 1 t) (pulse rn 5 t) :=
      (nonneg_pulse ln 1 t).trans (le_max_left ..)
    simp only [signal, missing.1, missing.2, pulse_false, max_self, zero_sub] at reaches
    linarith
  · rintro (left | right)
    · exact ⟨knot 3, le_of_eq (by simpa [left] using (samples ln lp rn rp).2.1.symm)⟩
    · exact ⟨knot 7, le_of_eq (by simpa [right] using (samples ln lp rn rp).2.2.2.symm)⟩

theorem signal_robust (ln lp rn rp : Bool) :
    Robust 1 (field (signal ln lp rn rp)) ↔
      (ln = true ∨ rn = true) ∧ (lp = true ∨ rp = true) := by
  rw [robust_iff _ (continuous_signal ..) zero_le_one le_rfl, negative_extreme, positive_extreme]

/-- Before the midpoint each request gives the same signal. After the
midpoint each data packet gives the same signal. -/
theorem separate_halves (ln lp rn rp : Bool) (t : Interval) :
    (t.val ≤ 1 / 2 → signal ln lp rn rp t = signal ln lp false false t) ∧
    (1 / 2 ≤ t.val → signal ln lp rn rp t = signal false false rn rp t) := by
  have absent (b : Bool) (c : ℝ) (far : 1 ≤ |8*t.val-c|) : pulse b c t = 0 := by
    cases b
    · rfl
    · exact max_eq_left (by change 1 - |8*t.val-c| ≤ 0; linarith)
  constructor
  · intro early
    have right (b : Bool) (c : ℝ) (hc : 5 ≤ c) := absent b c (by
      rw [abs_of_nonpos (by linarith : 8*t.val-c ≤ 0)]
      linarith)
    simp only [signal, right rp 7 (by norm_num), right rn 5 le_rfl, pulse_false]
  · intro late
    have left (b : Bool) (c : ℝ) (hc : c ≤ 3) := absent b c (by
      rw [abs_of_nonneg (by linarith : 0 ≤ 8*t.val-c)]
      linarith)
    simp only [signal, left lp 3 le_rfl, left ln 1 (by norm_num), pulse_false]

end PhysicalPnp.RobustRibbon
