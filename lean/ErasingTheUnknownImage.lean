import Mathlib

/-! The marked address is retained coherently on the unique-hit history.
Only the outgoing image needs to be erased. All coefficients are raw. -/
namespace ErasingTheUnknownImage
open Real

/-- h is the address amplitude and r is the full remaining miss mass.
The released uniform component is x', so subtract h*x' at the unknown image. -/
theorem split (h r x y : ℝ) (unit : h^2 + r = 1) :
    y - h*(r*x + h*y) = r*(y-h*x) := by
  nlinarith only [congrArg (fun a => a*y) unit]

/-- The first coordinate below is cos θ times the actual blank amplitude. -/
theorem wave (θ : ℝ) (x y : ℕ → ℝ) (x0 : x 0 = 0) (y0 : y 0 = 1)
    (sx : ∀ t, x (t+1) = cos θ * (cos θ*x t + sin θ*y t))
    (sy : ∀ t, y (t+1) = cos θ * (cos θ*y t - sin θ*x t)) (t : ℕ) :
    x t = cos θ ^ t * sin (t*θ) ∧ y t = cos θ ^ t * cos (t*θ) := by
  induction t with
  | zero => simp [x0,y0]
  | succ n ih =>
    rw [sx,sy,ih.1,ih.2,Nat.cast_succ,add_mul,one_mul,sin_add,cos_add,pow_succ]
    constructor <;> ring

theorem attenuate (u c e : ℝ) (h : 1-u^2 ≤ c)
    (g : 1-4*u^2 ≤ e) (e0 : 0 ≤ e) (e1 : e ≤ 1) :
    1-5*u^2 ≤ e*c := by
  nlinarith only [g,mul_le_mul_of_nonneg_left h e0,
    mul_le_mul_of_nonneg_right e1 (sq_nonneg u)]

/-- One outer step with the known miss attenuation c and combined
hit attenuation a, including the chance of erasure failure. -/
theorem batch (u c a x y : ℝ)
    (u0 : 0 ≤ u) (u1 : u ≤ 1/32) (hc : 1-u^2 ≤ c) (c1 : c ≤ 1)
    (ha : 1-5*u^2 ≤ a) (a1 : a ≤ 1)
    (x0 : 7/8 ≤ x) (x1 : x ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    x-2*u ≤ c*(x-u*y) ∧ y+u/2 ≤ a*(u*x+(1-u^2)*y) := by
  have u2 : u^2 ≤ u/32 := by nlinarith
  have c0 : 0 ≤ c := by linarith
  have a0 : 7/8 ≤ a := by linarith
  have l := mul_le_mul_of_nonneg_right hc (show 0 ≤ x by linarith)
  have m := mul_le_mul_of_nonneg_right c1 u0
  have b := mul_le_mul_of_nonneg_left y1 (mul_nonneg c0 u0)
  refine ⟨by nlinarith only [u0,u2,l,m,b,mul_le_mul_of_nonneg_left x1 (sq_nonneg u)], ?_⟩
  have k : (7/8)^2*u ≤ a*u*x := by
    have t := mul_le_mul_of_nonneg_right a0 u0
    nlinarith only [t,mul_le_mul_of_nonneg_left x0 (mul_nonneg (show 0 ≤ a by linarith) u0)]
  have q : 1 - a*(1-u^2) ≤ 6*u^2 := by
    nlinarith only [ha,mul_le_mul_of_nonneg_right a1 (sq_nonneg u)]
  nlinarith only [k,u2,u0,mul_le_mul_of_nonneg_right q y0,
    mul_le_mul_of_nonneg_left y1 (sq_nonneg u)]

#print axioms split
#print axioms wave
#print axioms attenuate
#print axioms batch
end ErasingTheUnknownImage
