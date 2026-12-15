import Mathlib

/-! A rotation between the full successful space and one rounded word.
    The second physical verification multiplies the weight in each
    two-dimensional block by the squared overlap of its two axes. -/
namespace SeparateVerificationAngles

open Real Finset

noncomputable def step (t : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  let b := sin t * v.1 + cos t * v.2
  (v.1 - 2*sin t*b, 2*cos t*b - v.2)

theorem rotate (a t : ℝ) :
    step t (cos a, sin a) = (cos (t + (t + a)), sin (t + (t + a))) := by
  ext <;> simp only [step, sin_add, cos_add]
  · linarith only [congrArg (· * cos a) (sin_sq_add_cos_sq t)]
  · linarith only [congrArg (· * sin a) (sin_sq_add_cos_sq t)]

theorem iterations (t : ℝ) (j : ℕ) :
    (step t)^[j] (1,0) = (cos (2*j*t), sin (2*j*t)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, rotate]
    push_cast
    rw [show t + (t + 2 * (j:ℝ) * t) = 2 * (j+1 : ℝ) * t by ring]

theorem verified (t : ℝ) (j : ℕ) :
    let v := (step t)^[j] (1,0)
    (sin t * (sin t * v.1 + cos t * v.2))^2 =
      sin t ^ 2 * sin ((2*j+1)*t) ^ 2 := by
  rw [iterations]
  dsimp
  rw [mul_pow, ← sin_add, show t + 2 * (j:ℝ) * t = (2*j+1)*t by ring]

theorem charge {ι : Type*} [Fintype ι] (w q F : ι → ℝ) (e : ℝ)
    (norm : ∑ i, w i = 1) (pos : ∀ i, 0 ≤ w i)
    (hq : ∀ i, 0 ≤ q i) (hF : ∀ i, 0 ≤ F i) (he : 0 ≤ e)
    (hit : ∀ i, e ≤ q i → 1/8 ≤ F i) :
    ∑ i, w i*q i ≤ 8*(∑ i, w i*(q i*F i)) + e := by
  have localBound (i : ι) : q i ≤ 8*(q i * F i) + e := by
    rcases le_total e (q i) with a | a
    · linarith only [mul_le_mul_of_nonneg_left (hit i a) (hq i), he]
    · linarith only [mul_nonneg (hq i) (hF i), a]
  have per (i : ι) : w i*q i ≤ 8*(w i * (q i*F i)) + w i*e := by
    linarith only [mul_le_mul_of_nonneg_left (localBound i) (pos i)]
  have h := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => per i)
  rwa [sum_add_distrib, ← mul_sum, ← sum_mul, norm, one_mul] at h

theorem both (k fit first mean result e : ℝ) (hk : 0 ≤ k)
    (good : 1/2 ≤ fit) (pass : 1/8 ≤ first)
    (gain : k/4 ≤ mean) (err : e ≤ k/8)
    (cost : mean ≤ 8*result + e) :
    k/1024 ≤ fit*first*result := by
  have h : k/64 ≤ result := by linarith
  have f : (1:ℝ)/2*(1/8) ≤ fit*first :=
    mul_le_mul good pass (by norm_num) (by linarith)
  linarith only [mul_le_mul f h (by positivity) (by linarith)]

#print axioms rotate
#print axioms iterations
#print axioms verified
#print axioms charge
#print axioms both
end SeparateVerificationAngles
