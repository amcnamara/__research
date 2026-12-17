import Mathlib

namespace ConsecutiveIndependentDirections

/-- At deficit d, failure to extend the independent suffix leaves its
    length unchanged or shortens it. m is the old length. -/
noncomputable def dependent (f : ℕ → ℝ) (d : ℕ) : ℕ → ℝ
  | 0 => f d
  | m+1 => (f d + dependent f (d+1) m)/2

noncomputable def step (r : ℕ) (f : ℕ → ℝ) (d : ℕ) :=
  if d = 0 then 0 else
    (1-(1/2:ℝ)^d) * f (d-1) + (1/2:ℝ)^d * dependent f d (r-d)

noncomputable def survive (r : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun d => if d = 0 then 0 else 1
  | i+1 => step r (survive r i)

noncomputable def potential (d : ℕ) : ℝ := if d = 0 then 0 else (4/3:ℝ)^d

lemma geometric (g : ℕ → ℝ) (c : ℝ) (hg : ∀ j, g j ≤ c * potential j)
    (hc : 0 ≤ c) (m d : ℕ) (hd : 0 < d) :
    dependent g d m ≤ (3/2:ℝ)*c*(4/3:ℝ)^d := by
  induction m generalizing d with
  | zero =>
    rw [dependent]
    apply (hg d).trans
    rw [potential, if_neg hd.ne']
    nlinarith [show 0 ≤ c * (4/3:ℝ)^d by positivity]
  | succ m ih =>
    have h := ih (d+1) (by omega)
    have hd' := hg d
    rw [potential, if_neg hd.ne'] at hd'
    rw [pow_succ] at h
    rw [dependent]
    linarith

theorem step_bound (r d : ℕ) (g : ℕ → ℝ) (c : ℝ)
    (hg : ∀ j, g j ≤ c * potential j) (hc : 0 ≤ c) :
    step r g d ≤ c*(15/16:ℝ)*potential d := by
  rcases d with _ | d
  · simp [step, potential]
  have tail := geometric g c hg hc (r-(d+1)) (d+1) (by omega)
  rcases d with _ | d
  · have hz := hg 0
    norm_num [potential] at hz tail
    norm_num [step, potential]
    linarith
  have hd := hg (d+1)
  rw [potential, if_neg (by omega)] at hd
  simp only [step, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel,
             potential]
  set q := (1/2:ℝ)^(d+1+1)
  have hq : q ≤ 1/4 := by
    calc
      _ ≤ (1/2:ℝ)^2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by norm_num
  have hq0 : 0 ≤ q := by unfold q; positivity
  have hq1 : 0 ≤ 1-q := by linarith
  have a := mul_le_mul_of_nonneg_left hd hq1
  have b := mul_le_mul_of_nonneg_left tail hq0
  have k := mul_le_mul_of_nonneg_right hq
      (show 0 ≤ c*(4/3:ℝ)^(d+1) by positivity)
  rw [pow_succ _ (d+1)] at b ⊢
  linarith

theorem manyWindows (r n : ℕ) :
    ∀ d, survive r n d ≤ (15/16:ℝ)^n * potential d := by
  induction n with
  | zero =>
    intro d
    by_cases hd : d = 0
    · simp [hd, survive, potential]
    simpa [survive, potential, hd] using one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4/3) (n := d)
  | succ n ih =>
    intro d
    rw [survive, pow_succ]
    exact step_bound r d _ _ ih (by positivity)

#print axioms geometric
#print axioms step_bound
#print axioms manyWindows

end ConsecutiveIndependentDirections
