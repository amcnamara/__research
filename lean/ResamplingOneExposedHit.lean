import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- On each row the two survival events share all random choices except
   that a hit on a fixed tag is redrawn from its complement. -/
namespace ExposedHit

theorem misses (s : ℕ) (u : ℝ) (hu' : u ≤ 1) :
    1 - (s:ℝ)*u ≤ (1-u)^s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, Nat.cast_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hu'))
    nlinarith only [show 0 ≤ (s:ℝ)*u^2 by positivity]

theorem disagreement (h c : ℕ) (p a j r b : ℝ)
    (hp : 0 ≤ p) (ha : 0 ≤ a) (hj : j ≤ p)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (rare : c*r ≤ 1/2)
    (first : j = p * (1-b)^(h-c))
    (second : j = a * (1-r)^c) :
    p+a-2*j ≤ p*(h*b + 2*c*r) := by
  have e : p*(1-(h:ℝ)*b) ≤ j := by
    rw [first]
    apply mul_le_mul_of_nonneg_left _ hp
    refine le_trans ?_ (misses (h-c) b hb')
    apply sub_le_sub_left
    apply mul_le_mul_of_nonneg_right _ hb
    exact_mod_cast Nat.sub_le h c
  have f : a*(1-(c:ℝ)*r) ≤ j :=
    (mul_le_mul_of_nonneg_left (misses c r hr') ha).trans_eq second.symm
  have small : a ≤ 2*p := by
    nlinarith only [f, hj, mul_le_mul_of_nonneg_left rare ha]
  have step := mul_le_mul_of_nonneg_right small (show 0 ≤ (c:ℝ)*r by positivity)
  nlinarith only [e, f, step]

/-- Collect the diagonal and the two copies of the strict triangular sum. -/
theorem price (n : ℕ) (p k : ℝ) (hk : 0 ≤ k) :
    n*p^2 + n*((n:ℝ)-1)*k*p^2 ≤ n*p*p + k*(n*p)^2 := by
  nlinarith only [show 0 ≤ (n:ℝ)*k*p^2 by positivity]

#print axioms disagreement
#print axioms price
end ExposedHit
