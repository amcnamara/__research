import OneIncidentPair
import Mathlib.Analysis.SpecialFunctions.Exp

namespace EntropyOfOnePivotPhase

private theorem rise (l y t : ℝ) (hl : 0 ≤ l) (hy : 0 ≤ y) (ht : 0 ≤ t)
    (ht' : t ≤ 1) (k : ℕ) :
    (l+t*y)^k - l^k ≤ t*(l+y)^k := by
  have h : l+t*y ≤ l+y := by nlinarith
  have ha : 0 ≤ l+t*y := add_nonneg hl (mul_nonneg ht hy)
  induction k with
  | zero => simpa
  | succ k ih =>
    have h₁ := mul_le_mul_of_nonneg_right ih hl
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h k) (mul_nonneg ht hy)
    rw [pow_succ, pow_succ, pow_succ]
    linarith

-- Coefficient by coefficient in the binary entropy deficit.
theorem replacement (x y z a b s : ℝ) (h : x^2+y^2+z^2 ≤ 1)
    (hab : a^2+b^2 ≤ 1) (hs : s^2 ≤ 1) (k : ℕ) :
    ((a*z+s*b*y)^2)^(k+1) - (z^2)^(k+1) ≤ s^2*(1-x^2) := by
  have h₀ := add_nonneg (sq_nonneg z) (mul_nonneg (sq_nonneg s) (sq_nonneg y))
  have h₁ : (a*z+s*b*y)^2 ≤ z^2+s^2*y^2 := by
    nlinarith [mul_le_mul_of_nonneg_right hab h₀, sq_nonneg (b*z-a*s*y)]
  have h₂ : z^2+y^2 ≤ 1 := by nlinarith [sq_nonneg x]
  have h₃ : (z^2+y^2)^(k+1) ≤ 1-x^2 := by
    have ht := add_nonneg (sq_nonneg z) (sq_nonneg y)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ ht h₂ : (z^2+y^2)^k ≤ 1) ht]
  have hp := pow_le_pow_left₀ (sq_nonneg _) h₁ (k+1)
  linarith [rise (z^2) (y^2) (s^2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) hs (k+1),
    mul_le_mul_of_nonneg_left h₃ (sq_nonneg s)]

open OneIncidentPair

theorem drop_largest (m : ℝ) (hm : m ≤ 1) (xs : List ℝ)
    (h : ∀ p ∈ xs, 0 ≤ p ∧ p ≤ m) :
    (1-m)*one xs ≤ xs.sum * zero xs ∧
    zero xs ≤ Real.exp (-xs.sum) ∧ 0 ≤ xs.sum := by
  induction xs with
  | nil => simp [one, zero]
  | cons p ps ih =>
    obtain ⟨hp,hpm⟩ := h p (List.mem_cons_self ..)
    have hr := fun t (ht : t ∈ ps) => h t (List.mem_cons_of_mem _ ht)
    obtain ⟨ho,he,hz⟩ := ih hr
    have hzero := (site ps (fun t ht => ⟨(hr t ht).1, (hr t ht).2.trans hm⟩)).1
    have hn : 0 ≤ 1-p := by linarith
    simp only [List.sum_cons, one, zero]
    refine ⟨?_, ?_, add_nonneg hp hz⟩
    · linarith [mul_le_mul_of_nonneg_left ho hn,
        mul_le_mul_of_nonneg_right hpm (mul_nonneg hp hzero)]
    · rw [neg_add, Real.exp_add]
      apply mul_le_mul _ he hzero (Real.exp_pos _).le
      linarith [Real.add_one_le_exp (-p)]

theorem budget (m : ℝ) (hm : m ≤ 1) (xs : List ℝ)
    (h : ∀ p ∈ xs, 0 ≤ p ∧ p ≤ m) :
    (1-m)*one xs ≤ Real.exp (-1) := by
  obtain ⟨ha,hb,hc⟩ := drop_largest m hm xs h
  have hd : xs.sum ≤ Real.exp (xs.sum-1) := by linarith [Real.add_one_le_exp (xs.sum-1)]
  apply (ha.trans (mul_le_mul_of_nonneg_left hb hc)).trans
  apply (mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le).trans
  rw [← Real.exp_add, show xs.sum-1 + -xs.sum = -1 by ring]

#print axioms replacement
#print axioms drop_largest
#print axioms budget
end EntropyOfOnePivotPhase
