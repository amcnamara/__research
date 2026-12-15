import Mathlib

/-! A hard cap on the coherent trial even for a zero training flag.
The large-angle branch uses the granted BBHT mean. -/
namespace CappedTrainingAngles
open Real Finset

theorem chord (x : ℝ) (hx : 0 ≤ x) (h : x ≤ π/2) : x/2 ≤ sin x := by
  have c : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ pi_pos]
    linarith [pi_lt_four]
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right c hx]) (mul_le_sin hx h)

/-- Each iteration in the upper half has a quadratic gain when the cap
is too short for the large-angle estimate. -/
theorem late (x L u : ℝ) (hx : 0 ≤ x) (quarter : x ≤ π/4)
    (hL : 0 ≤ L) (small : L*sin (2*x) ≤ 1)
    (low : L ≤ u) (high : u ≤ 2*L) :
    L^2*sin x^2/4 ≤ sin (u*x)^2 := by
  have bound : 2*L*x ≤ π/2 := by
    have h := mul_le_sin (show 0 ≤ 2*x by linarith) (show 2*x ≤ π/2 by linarith)
    have k := (mul_le_mul_of_nonneg_left h hL).trans small
    have w : L*(2/π*(2*x)) * π = 4*L*x := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_right k pi_pos.le]
  have hux := mul_le_mul_of_nonneg_right high hx
  have hux' : 0 ≤ u*x := mul_nonneg (hL.trans low) hx
  have a := chord (u*x) hux' (hux.trans bound)
  have b : L*sin x/2 ≤ sin (u*x) := by
    linarith [mul_le_mul_of_nonneg_left (sin_le hx) hL, mul_le_mul_of_nonneg_right low hx]
  have c := sin_nonneg_of_nonneg_of_le_pi hx (by linarith [pi_pos])
  have z := pow_le_pow_left₀ (show 0 ≤ L*sin x/2 by positivity) b 2
  linarith only [z]

noncomputable def pair (x : ℝ) (n i : ℕ) : ℝ :=
  sin ((2*(i:ℝ)+1)*x)^2 + sin ((2*((i:ℝ)+n)+1)*x)^2

theorem shortMean (x : ℝ) (n : ℕ) (hn : 0 < n) (hx : 0 ≤ x)
    (h : x ≤ π/4) (hs : (2*n:ℝ)*sin (2*x) ≤ 1) :
    (2*n:ℝ)^2*sin x^2/16 ≤ (∑ i ∈ range n, pair x n i)/(4*n) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have each : ∀ i ∈ range n, (2*n:ℝ)^2*sin x^2/4 ≤ pair x n i := by
    intro i hi
    have h1 : (i:ℝ)+1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hi))
    have h2 : 0 ≤ (i:ℝ) := by positivity
    apply le_trans _ (le_add_of_nonneg_left (sq_nonneg _))
    exact late x (2*n) _ hx h (by positivity) hs (by linarith) (by linarith)
  have z := sum_le_sum each
  rw [sum_const,card_range,nsmul_eq_mul] at z
  rw [le_div_iff₀ (by positivity)]
  linarith only [z]

theorem cap (q L F : ℝ) (hq : 0 ≤ q) (hL : 0 < L)
    (split : 1/8 ≤ F ∨ L^2*q/16 ≤ F) :
    q ≤ 16*(q + 1/L^2)*F := by
  rcases split with h | h
  · have m := mul_le_mul_of_nonneg_left h (show 0 ≤ q + 1/L^2 by positivity)
    linarith [show 0 ≤ 1/L^2 by positivity]
  · have m := mul_le_mul_of_nonneg_left h (show 0 ≤ 16*(q + 1/L^2) by positivity)
    refine le_trans ?_ m
    have hEq : 16*(q+1/L^2)*(L^2*q/16) = q+(L*q)^2 := by field_simp; ring
    rw [hEq]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem scaled (D G B X : ℝ) (hX : 0 ≤ X)
    (den1 : D ≤ 3*B) (den2 : G ≤ B) :
    16*(D+G)*X ≤ 64*B*X := by
  exact mul_le_mul_of_nonneg_right (by linarith) hX

#print axioms chord
#print axioms late
#print axioms shortMean
#print axioms cap
#print axioms scaled
end CappedTrainingAngles
