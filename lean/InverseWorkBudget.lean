import Mathlib

/-! The signed region of one frequency and the cost of the reverse steps. -/
namespace InverseWorkBudget
open Finset

/-- x is positive-frequency mass minus negative-frequency mass.
    rev is the crossing weight only on inverse slots, zero elsewhere. -/
theorem crossing (t : ℕ) (x total rev : ℕ → ℝ) (D R : ℝ)
    (start : x 0 = 0) (cap : x t ≤ 2 * D)
    (step : ∀ k < t, total k = x (k+1) - x k + 2 * rev k)
    (back : ∑ k ∈ range t, rev k ≤ 4*D*R) :
    ∑ k ∈ range t, total k ≤ (2+8*R)*D := by
  have eq := sum_congr (s₁ := range t) rfl
    (fun k hk => step k (mem_range.mp hk))
  rw [eq, sum_add_distrib, sum_range_sub, ← mul_sum]
  linarith

/-- E is the corresponding empty traffic. Use Cauchy at a time
    maximizing the restricted overlap deficit D. -/
theorem deficit (D E M R : ℝ) (nonneg : 0 ≤ E) (r0 : 0 ≤ R)
    (schwarz : D^2 ≤ E*M) (traffic : M ≤ (2+8*R)*D) :
    D ≤ (2+8*R)*E := by
  by_cases hd : 0 < D
  · apply le_of_mul_le_mul_right _ hd
    nlinarith only [schwarz, mul_le_mul_of_nonneg_left traffic nonneg]
  exact (le_of_not_gt hd).trans (by positivity)

/-- Sum fresh success over labels. The estimate uses the squared
    norm of the marked state minus the restricted empty one. -/
theorem aggregate {ι : Type*} [Fintype ι] (hit guess D E : ι → ℝ)
    (T R : ℝ) (r0 : 0 ≤ R)
    (charged : ∀ i, hit i ≤ 2*guess i + 4*D i)
    (empty : ∑ i, guess i ≤ 1)
    (mass : ∑ i, E i ≤ T)
    (cap : ∀ i, D i ≤ (2+8*R)*E i) :
    ∑ i, hit i ≤ 2 + (8+32*R)*T := by
  have s := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => charged i)
  have g := sum_le_sum (fun i (_ : i ∈ (univ : Finset ι)) => cap i)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at s
  rw [← mul_sum] at g
  linarith only [s,g,empty,mul_le_mul_of_nonneg_left mass
    (show 0 ≤ 2+8*R by positivity)]

/-- A small batch has hit parameter u. The amplitude guarantee is
    unnormalized, so it includes discarded collisions and work. -/
theorem gain (t : ℕ) (u a b c e : ℝ) (x y : ℕ → ℝ)
    (lo : 0 ≤ u) (hi : u ≤ 1/16) (endpt : t*u ≤ 1/16)
    (start : x 0 = 1) (blank : y 0 = 0)
    (step : ∀ i < t, x (i+1) = a*x i - b*y i ∧ y (i+1) = c*x i + e*y i)
    (cap : ∀ i < t, x i ≤ 1 ∧ y i ≤ 1)
    (diag : 1-2*u^2 ≤ a ∧ 1-2*u^2 ≤ e)
    (off : 0 ≤ b ∧ b ≤ u ∧ (1-u^2)*u ≤ c) :
    1-2*t*u ≤ x t ∧ t*u/2 ≤ y t := by
  induction t with
  | zero => simp [start,blank]
  | succ n ih =>
    push_cast at endpt ⊢
    obtain ⟨l,r⟩ := ih (by linarith) (fun i h => step i (by omega))
      (fun i h => cap i (by omega))
    obtain ⟨hx,hy⟩ := cap n (by omega)
    obtain ⟨ha,he⟩ := diag
    obtain ⟨hb,hb',hc⟩ := off
    obtain ⟨sx,sy⟩ := step n (by omega)
    have hx' : 7/8 ≤ x n := by linarith
    have hy' : 0 ≤ y n := le_trans (by positivity) r
    have hu : 2*u^2 ≤ u/8 := by nlinarith
    have hc' : (7/8)*u ≤ c := by
      have : 7/8 ≤ 1-u^2 := by nlinarith
      exact (mul_le_mul_of_nonneg_right this lo).trans hc
    constructor
    · linarith only [l, lo, sx, hb', hu,
        mul_le_mul_of_nonneg_right ha (show 0 ≤ x n by linarith),
        mul_le_mul_of_nonneg_left hx (sq_nonneg u),
        mul_le_mul_of_nonneg_left hy hb]
    linarith only [r, sy, hu, lo,
      mul_le_mul_of_nonneg_right he hy',
      mul_le_mul_of_nonneg_left hy (sq_nonneg u),
      mul_le_mul_of_nonneg_right hc' (show 0 ≤ x n by linarith),
      mul_le_mul_of_nonneg_left hx' (show 0 ≤ u by assumption)]

#print axioms crossing
#print axioms deficit
#print axioms aggregate
#print axioms gain
end InverseWorkBudget
