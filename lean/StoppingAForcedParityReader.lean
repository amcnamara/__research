import Mathlib.Tactic

namespace StoppingAForcedParityReader
open Finset

/-- Conditional law over forced histories and reader tapes. Fair timeout
    has expected signed contribution zero. Each path pays an initial tick. -/
theorem retain {ι : Type*} (I : Finset ι) (w score : ι → ℝ) (time : ι → ℕ)
    (T : ℕ) (B δ : ℝ) (hT : 0 < T)
    (hw : ∀ i ∈ I, 0 ≤ w i) (unit : ∑ i ∈ I, w i = 1)
    (ht : ∀ i ∈ I, 1 ≤ time i) (hs : ∀ i ∈ I, score i ≤ 1)
    (clock : ∑ i ∈ I, w i * time i ≤ B)
    (corr : δ ≤ ∑ i ∈ I, w i * score i) :
    δ - (B-1)/(T:ℝ) ≤ ∑ i ∈ I, w i * (if time i ≤ T then score i else 0) := by
  have hp : 0 < (T:ℝ) := by positivity
  have e : ∑ i ∈ I, ((w i * score i)*T -
        (w i * (if time i ≤ T then score i else 0))*T) ≤
      ∑ i ∈ I, (w i * time i - w i) := by
    apply sum_le_sum
    intro i hi
    have hiw := hw i hi
    split
    · have h : (1:ℝ) ≤ time i := by exact_mod_cast ht i hi
      linarith only [mul_le_mul_of_nonneg_left h hiw]
    · rename_i h
      have h' : (T:ℝ)+1 ≤ time i := by exact_mod_cast Nat.lt_of_not_ge h
      have a := mul_le_mul_of_nonneg_right (hs i hi) hp.le
      linarith only [mul_le_mul_of_nonneg_left h' hiw,
        mul_le_mul_of_nonneg_left a hiw]
  rw [sum_sub_distrib, ← sum_mul, ← sum_mul, sum_sub_distrib, unit] at e
  rw [sub_le_comm, le_div_iff₀ hp]
  linarith only [e, clock,
    mul_le_mul_of_nonneg_right corr hp.le]

/-- The sharp ratio for a deterministic cap, before integer rounding.
    m is the budget after the first mandatory tick. -/
theorem cap (m δ T : ℝ) (hm : 0 < m) (ht : 0 < T) (live : m < δ*T) :
    27*m*(δ-m/T)^2 ≤ 4*δ^3*T ∧
      (27*m*(δ-m/T)^2 = 4*δ^3*T ↔ δ*T = 3*m) := by
  have h : 0 < 4*(δ*T)-3*m := by linarith
  have id : (4*δ^3*T-27*m*(δ-m/T)^2)*T^2 =
      (δ*T-3*m)^2*(4*(δ*T)-3*m) := by
    field_simp
    ring
  have h2 : 0 < T^2 := by positivity
  constructor
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ h2
    rw [id]
    positivity
  · rw [← sub_eq_zero, ← neg_eq_zero, neg_sub]
    rw [← mul_eq_zero_iff_right h2.ne', id, mul_eq_zero_iff_right h.ne',
      sq_eq_zero_iff, sub_eq_zero]

#print axioms retain
#print axioms cap
end StoppingAForcedParityReader
