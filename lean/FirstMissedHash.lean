import Mathlib.Tactic

namespace FirstMissedHash
open Finset

/-- A planted success can postpone the first failure below the safe
width only if no independent random target succeeded there. -/
theorem skip (B : ℕ) (s r C : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hc : 0 ≤ C) (link : r ≤ C*s) :
    r * (1-s)^B ≤ C / (B+1) := by
  have h0 : 0 ≤ 1-s := sub_nonneg.mpr hs'
  have h1 : 1-s ≤ 1 := sub_le_self _ hs
  have h : (B+1 : ℝ) * (s * (1-s)^B) ≤ 1 := by
    calc
      _ = ∑ _j ∈ range (B+1), s * (1-s)^B := by simp
      _ ≤ ∑ j ∈ range (B+1), ((1-s)^j - (1-s)^(j+1)) := by
        apply sum_le_sum
        intro j hj
        have hle : j ≤ B := Nat.le_of_lt_succ (mem_range.mp hj)
        rw [pow_succ]
        nlinarith only [mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one h0 h1 hle) hs]
      _ ≤ 1 := by
        rw [sum_range_sub', pow_zero]
        exact sub_le_self _ (pow_nonneg h0 _)
  apply (le_div_iff₀ (by positivity : (0:ℝ) < B+1)).2
  calc
    _ ≤ C*s * (1-s)^B * (B+1) := by gcongr
    _ = C * ((B+1) * (s * (1-s)^B)) := by ring
    _ ≤ C := mul_le_of_le_one_right hc h

/-- An extractor is attempted on each accepted training example.
Each selected width is a subevent of the corresponding planted trial. -/
theorem charge {ι : Type} (I : Finset ι) (old next selected : ι → ℝ)
    (incl : ∀ i ∈ I, selected i ≤ next i - old i) :
    ∑ i ∈ I, selected i ≤ ∑ i ∈ I, next i - ∑ i ∈ I, old i := by
  rw [← sum_sub_distrib]
  exact sum_le_sum incl

/-- Conditional on no additional progress at low miss rate, a uniform
random training prefix has small expected miss probability. -/
theorem train (R : ℕ) (V p : ℕ → ℝ) (a e N : ℝ)
    (start : 0 ≤ V 0) (cap : V R ≤ N)
    (step : ∀ i < R, a * (p i - e) ≤ V (i+1) - V i) :
    a * (∑ i ∈ range R, p i) ≤ N + a * (R * e) := by
  have h := sum_le_sum (s := range R) (fun i hi => step i (mem_range.mp hi))
  rw [← mul_sum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_range_sub] at h
  linarith

/-- Bias from the ordinary first verified output has a direct coupling:
the target is a mixture of this distribution with residual mass 1-r. -/
theorem posterior (r a b : ℝ) (hr : r ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    |a - (r*a+(1-r)*b)| ≤ 1-r := by
  rw [show a - (r*a+(1-r)*b) = (1-r)*(a-b) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hr)]
  have h : |a-b| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact mul_le_of_le_one_right (sub_nonneg.mpr hr) h

end FirstMissedHash
