import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Interpolate a minority profile with short random heights.
The price common to both estimates is retained in the last lemma. -/

namespace MinorityHeight

open Finset

def tail (t a j : ℕ) : ℚ :=
  (t.descFactorial j : ℚ) / (a.descFactorial j : ℚ)

def mass (t a j : ℕ) : ℚ := tail t a j - tail t a (j+1)

lemma tail_end (t a j : ℕ) (h : t < j) : tail t a j = 0 := by
  simp [tail, Nat.descFactorial_of_lt h]

lemma denom (a i : ℕ) (h : i ≤ a) : (0 : ℚ) < a.descFactorial i := by
  have p : (0 : ℕ) < a.descFactorial i := Nat.pos_of_ne_zero (fun eq =>
    (not_lt_of_ge h) (Nat.descFactorial_eq_zero_iff_lt.mp eq))
  exact_mod_cast p

lemma halve (t a i : ℕ) (h : 2*t ≤ a) :
    2 * tail t a (i+1) ≤ tail t a i := by
  by_cases hi : i < t
  · have hp := denom a i (by omega)
    have hq : (0 : ℚ) < (a-i : ℕ) := by
      exact_mod_cast (show (0 : ℕ) < a-i by omega)
    have hm : 2 * ((t-i : ℕ) : ℚ) ≤ ((a-i : ℕ) : ℚ) := by
      exact_mod_cast (show 2 * (t-i) ≤ a-i by omega)
    have hx : (0 : ℚ) ≤ t.descFactorial i := by positivity
    unfold tail
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul]
    rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos hq hp) hp]
    nlinarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm hx) hp.le]
  · rw [tail_end _ _ _ (by omega), mul_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma mass_pos (t a i : ℕ) (h : 2*t ≤ a) : 0 ≤ mass t a i := by
  have h0 : 0 ≤ tail t a (i+1) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  unfold mass
  linarith [halve t a i h]

lemma tail_sum (t a p : ℕ) :
    ∑ i ∈ range (t+1), (if p ≤ i then mass t a i else 0) = tail t a p := by
  have aux : ∀ u : ℕ, ∑ i ∈ range u, (if p ≤ i then mass t a i else 0) =
      tail t a p - tail t a (max p u) := by
    intro u
    induction u with
    | zero => simp
    | succ u ih =>
      rw [sum_range_succ, ih]
      by_cases e : p ≤ u
      · rw [if_pos e, max_eq_right e, max_eq_right (by omega : p ≤ u+1)]
        unfold mass
        ring
      · rw [if_neg e, max_eq_left (by omega : u ≤ p), max_eq_left (by omega : u+1 ≤ p)]
        simp
  rw [aux, tail_end t a (max p (t+1)) (by omega), sub_zero]

lemma prob (t a : ℕ) : ∑ i ∈ range (t+1), mass t a i = 1 := by
  simpa [tail] using tail_sum t a 0

/-- The test vector only needs the coarse step and a height cut. -/
theorem interpolate (t a r : ℕ) (h : 2*t ≤ a) (F : ℕ → ℚ) :
    ∑ i ∈ range (t+1), mass t a i *
      (∑ p ∈ range (r+1), if p ≤ i then (a.descFactorial p : ℚ)*F p else 0) =
    ∑ p ∈ range (r+1), (t.descFactorial p : ℚ)*F p := by
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  have e : ∀ i : ℕ,
      mass t a i * (if p ≤ i then (a.descFactorial p : ℚ)*F p else 0) =
      (if p ≤ i then mass t a i else 0) * ((a.descFactorial p : ℚ)*F p) := by
    intro i
    split <;> simp
  simp only [e, ← sum_mul, tail_sum]
  by_cases h0 : p ≤ t
  · have hp := denom a p (by omega)
    rw [← mul_assoc, tail, div_mul_cancel₀ _ hp.ne']
  · rw [tail_end t a p (by omega), Nat.descFactorial_of_lt (by omega : t < p)]
    simp

/-- Combining a clipped envelope with an estimate for the rounded
profile eliminates a large linear Bernstein error on a sparse bin. -/
theorem combine (err g x y : ℚ) (hg : 0 ≤ g) (hp : x*y ≤ g^2)
    (hx : err ≤ g+x) (hy : err ≤ g+y) : err ≤ 2*g := by
  by_contra! e
  have a : x > g := by linarith only [e,hx]
  have b : y > g := by linarith only [e,hy]
  nlinarith only [hp,mul_lt_mul_of_pos_left b (lt_of_le_of_lt hg a),
    mul_le_mul_of_nonneg_right a.le hg]

#print axioms MinorityHeight.halve
#print axioms MinorityHeight.prob
#print axioms MinorityHeight.mass_pos
#print axioms MinorityHeight.interpolate
#print axioms MinorityHeight.combine

end MinorityHeight
