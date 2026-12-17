import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- Sort the completed contributions to a character in descending order of
their ternary exponent. Trace n j r means we have n steps left, the next
exponent can be at most j and the signed imbalance is r. A binary gate
inside a ternary sum can contribute two whole children. -/
namespace FreeLeaf

inductive Trace : ℕ → ℕ → ℤ → Prop where
  | start (d : ℕ) : Trace d d (3^d)
  | move {n j k : ℕ} {r : ℤ} (prev : Trace (n+1) (j+k) r)
      (a : ℤ) (low : -2 ≤ a) (high : a ≤ 2) :
      Trace n j (r - 2*a*3^j)

private lemma three (k : ℕ) : ∃ v : ℤ, 3^k = 2*v+1 := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨v,hv⟩ := ih
    exact ⟨3*v+1, by rw [pow_succ, hv]; ring⟩

private lemma pos (k : ℕ) : 0 < (3:ℤ)^k :=
  pow_pos (by decide) _

private lemma mono {a b : ℕ} (h : a ≤ b) : (3:ℤ)^a ≤ 3^b :=
  pow_le_pow_right₀ (by decide) h

theorem imbalance {n j : ℕ} {r : ℤ} (h : Trace n j r) :
    (3:ℤ)^n ≤ |r| ∧ ∃ z : ℤ, r = (2*z+1)*3^j := by
  induction h with
  | start d => exact ⟨le_abs_self _, 0, by ring⟩
  | @move n j k r prev a low high ih =>
    obtain ⟨hr, z, hz⟩ := ih
    obtain ⟨v, hv⟩ := three k
    have odd : ∃ t : ℤ, r-2*a*3^j = (2*t+1)*3^j := by
      refine ⟨2*z*v+z+v-a, ?_⟩
      rw [hz,pow_add,hv]
      ring
    refine ⟨?_, odd⟩
    rcases le_or_gt n j with hj | hj
    · obtain ⟨t, ht⟩ := odd
      have one : 1 ≤ |2*t+1| := by
        rcases abs_cases (2*t+1) with p | p <;> omega
      rw [ht, abs_mul, abs_of_pos (pos j)]
      exact (mono hj).trans (le_mul_of_one_le_left (pos j).le one)
    · have level := mono (a := j+1) (b := n) hj
      have factor : |2*a| ≤ 4 := abs_le.mpr ⟨by omega, by omega⟩
      have loss := abs_sub_abs_le_abs_sub r (r-2*a*3^j)
      rw [sub_sub_cancel, abs_mul, abs_of_pos (pos j)] at loss
      rw [pow_succ] at hr level
      linarith only [hr,level,loss,pos j,mul_le_mul_of_nonneg_right factor (pos j).le]

/-- The smaller side stays strictly below half even if every unspent
tap blocks one additional leaf. -/
theorem reserve {n j d : ℕ} {w b : ℤ}
    (h : Trace n j ((3:ℤ)^d-2*w))
    (left : b ≤ w+n) (right : b ≤ (3:ℤ)^d-w+n) :
    2*b < (3:ℤ)^d := by
  have grow (m : ℕ) : 2*(m:ℤ)+1 ≤ (3:ℤ)^m := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith only [ih, pos m]
  have ht := (grow n).trans (imbalance h).1
  rcases abs_cases ((3:ℤ)^d-2*w) with e | e <;> omega

#print axioms FreeLeaf.imbalance
#print axioms FreeLeaf.reserve

end FreeLeaf
