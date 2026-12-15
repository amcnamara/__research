import Mathlib

open Finset
namespace SineWindowAndAmbiguousBins

/-- Interior indices are 1 through w. The two extra samples are signed reflections. -/
theorem firstHarmonic (w : ℕ) (a : ℕ → ℝ) (c t : ℝ)
    (rec : ∀ i < w, a i + a (i+2) = 2*c*a (i+1))
    (norm : ∑ i ∈ range w, a (i+1)^2 = 1)
    (left : a 0 = -a 1) (right : a (w+1) = -a w) (equal : a w = a 1) :
    (∑ i ∈ range w, a i * a (i+1)) + a 1 ^ 2 + a 1 * a w * t =
      c + a 1 ^ 2 * (1+t) := by
  let f := fun i => a i * a (i+1)
  have hs : (∑ i ∈ range w, f (i+1)) + f 0 =
      (∑ i ∈ range w, f i) + f w := by
    rw [← sum_range_succ', ← sum_range_succ]
  have he : f 0 = f w := by
    dsimp [f]
    rw [left, right, equal]
    ring
  rw [he] at hs
  have same := add_right_cancel hs
  have h : (∑ i ∈ range w, (f i + f (i+1))) = 2*c := by
    calc
      _ = ∑ i ∈ range w, (2*c) * a (i+1)^2 := by
        apply sum_congr rfl
        intro i hi
        dsimp [f]
        have g := congrArg (fun r => r * a (i+1)) (rec i (mem_range.mp hi))
        dsimp at g
        linarith
      _ = _ := by rw [← mul_sum, norm, mul_one]
  rw [sum_add_distrib, same] at h
  change (∑ i ∈ range w, f i) + a 1 ^ 2 + a 1 * a w * t = _
  rw [equal]
  linarith

theorem unionCharge {m b w r tau e : ℝ}
    (hm : 0 ≤ m) (hb : 0 ≤ b) (hw : 0 < w) (hr : 0 < r)
    (wide : 8*b*m ≤ w*tau) (many : 8*m ≤ r*tau)
    (distance : w*e ≤ 1) :
    2*m*(b*e+1/r) ≤ tau/2 := by
  have h : 8*b*m*e ≤ tau := by
    apply le_of_mul_le_mul_left _ hw
    nlinarith [mul_le_mul_of_nonneg_left distance (show 0 ≤ 8*b*m by positivity)]
  have h' : 8*m/r ≤ tau := (div_le_iff₀ hr).mpr (by linarith)
  simp only [div_eq_mul_inv] at h'
  rw [mul_add, one_div]
  linarith

theorem noneHit {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℕ) :
    (1 + m*x) * (1-x)^m ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [pow_succ]
    have pos : 0 ≤ (1-x)^m := pow_nonneg (sub_nonneg.mpr hx.2) _
    nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ (m:ℝ)+1 by positivity)
      (sq_nonneg x)) pos]

theorem firstMiss {x tau : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (m : ℕ)
    (small : tau ≤ 1/5) (err : 2/5 * (1-(1-x)^m) ≤ tau) :
    (m:ℝ)*x ≤ 5*tau := by
  have pos := mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hx.1
  nlinarith [noneHit hx m, mul_le_mul_of_nonneg_right err pos,
    mul_le_mul_of_nonneg_right small pos]

end SineWindowAndAmbiguousBins

#print axioms SineWindowAndAmbiguousBins.firstHarmonic
#print axioms SineWindowAndAmbiguousBins.unionCharge
#print axioms SineWindowAndAmbiguousBins.noneHit
#print axioms SineWindowAndAmbiguousBins.firstMiss
