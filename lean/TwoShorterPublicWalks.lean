import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TwoShorterPublicWalks

/-- X is the absolute character average without exposed vertices,
D its no-hit part and H the adverse part. B pays the latter.
The coefficient four is what must arrive from the shorter pairs. -/
theorem step {X D H B : ℝ}
    (hx : 0 ≤ X) (hd : X/2 ≤ D) (hh : 0 ≤ H) (hb : H ≤ B) :
    (X+B)^2/16 ≤ D^2 - 2*D*H - H^2 + 4*B^2 := by
  have h₁ := mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ D + X/2 by linarith)
  have h₂ := mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ B + H by linarith)
  nlinarith [sq_nonneg (D-2*H),sq_nonneg (X-B),sq_nonneg B]

/-- Unnormalized geometric mixing with newest coefficient one. -/
def mix (ρ : ℝ) (f : ℕ → ℝ) : ℕ → ℝ
  | 0 => f 0
  | t+1 => f (t+1) + ρ * mix ρ f t

theorem positive (ρ u : ℝ) (X D H B : ℕ → ℝ)
    (weight : 64*u^2 ≤ ρ)
    (x : ∀ i, 0 ≤ X i) (nohit : ∀ i, X i/2 ≤ D i)
    (hit : ∀ i, 0 ≤ H i) (bound : ∀ i, H i ≤ B i)
    (start : B 0 = 0) (advance : ∀ i, B (i+1) ≤ u*(X i + B i)) (t : ℕ) :
    (X t+B t)^2/16 ≤ mix ρ (fun i => D i^2-2*D i*H i-H i^2) t := by
  induction t with
  | zero =>
    have h := step (x 0) (nohit 0) (hit 0) (bound 0)
    simpa [mix,start] using h
  | succ t ih =>
    rw [mix]
    have nonneg : 0 ≤ ρ := by nlinarith [sq_nonneg u]
    have m := mul_le_mul_of_nonneg_left ih nonneg
    have w := mul_le_mul_of_nonneg_right weight
      (show 0 ≤ (X t+B t)^2/16 by nlinarith [sq_nonneg (X t+B t)])
    have bn (i : ℕ) := (hit i).trans (bound i)
    have small := mul_self_le_mul_self (bn _) (advance t)
    have paid : 4*B (t+1)^2 ≤ 64*u^2*((X t+B t)^2/16) := by
      nlinarith only [small]
    exact (step (x _) (nohit _) (hit _) (bound _)).trans
      (add_le_add (le_refl _) (paid.trans (w.trans m)))

end TwoShorterPublicWalks

#print axioms TwoShorterPublicWalks.positive
