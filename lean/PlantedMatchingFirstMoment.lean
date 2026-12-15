import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! The first moment for alternative choices of the planted triples.
A constant depending only on the number of open ports is kept outside. -/
namespace PlantedMatchingFirstMoment

def weight (d k : ℕ) : ℚ :=
  d.choose k * (8 : ℚ)^k / ((2*d).choose k : ℚ)^2

private theorem step {n k : ℕ} (hk : k ≤ n) :
    (n.choose (k+1) : ℚ) * (k+1 : ℚ) = (n.choose k : ℚ) * (n - (k : ℚ)) := by
  rw [← Nat.cast_sub hk]
  exact_mod_cast Nat.choose_succ_right_eq n k

theorem first {d : ℕ} (hd : 0 < d) : weight d 1 = 2 / (d : ℚ) := by
  simp only [weight, Nat.choose_one_right, pow_one, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  ring

theorem recurrence {d k : ℕ} (h : k < d) :
    weight d (k+1) * (2*(d : ℚ)-k)^2 =
      weight d k * (8*((d : ℚ)-k)*(k+1 : ℚ)) := by
  have hs := step (n := 2*d) (k := k) (by omega)
  push_cast at hs
  have ht := step h.le
  have a : (0 : ℚ) < (2*d).choose k := by exact_mod_cast Nat.choose_pos (by omega)
  have b : (0 : ℚ) < (2*d).choose (k+1) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold weight
  rw [pow_succ]
  field_simp
  have hh : (((2*d).choose k : ℚ) * (2*d-(k : ℚ)))^2 =
      (((2*d).choose (k+1) : ℚ) * (k+1 : ℚ))^2 := by rw [hs]
  linear_combination 8 * 8^k * (d.choose (k+1) : ℚ) * hh +
    8 * 8^k * (((2*d).choose (k+1) : ℚ)^2) * (k+1 : ℚ) * ht

theorem tail {d k : ℕ} (h : k < d) :
    (k : ℚ) * weight d (k+1) ≤ (k+1 : ℚ) * weight d k := by
  have hp : (0 : ℚ) < 2 * d - (k : ℚ) := sub_pos.mpr (by exact_mod_cast (show k < 2*d by omega))
  have hw : 0 ≤ weight d k := by unfold weight; positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [mul_assoc, recurrence h]
  have hs := mul_nonneg (mul_nonneg hw (show 0 ≤ (k+1 : ℚ) by positivity))
      (sq_nonneg (2 * d - 3 * (k : ℚ)))
  linarith only [hs]

theorem early {d k : ℕ} (hk : 1 ≤ k) (h : 10*k ≤ d) :
    2 * weight d (k+1) ≤ weight d k := by
  have hl : k < d := by omega
  have hp : (0 : ℚ) < 2 * d - (k : ℚ) := sub_pos.mpr (by exact_mod_cast (show k < 2*d by omega))
  have hw : 0 ≤ weight d k := by unfold weight; positivity
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [mul_assoc, recurrence hl]
  have hc : 10 * (k : ℚ) ≤ d := by exact_mod_cast h
  have ht : (1 : ℚ) ≤ k := by exact_mod_cast hk
  have he : 0 ≤ (2 * d - (k : ℚ))^2 - 16*(d-k : ℚ)*(k+1 : ℚ) := by
    have h1 : 0 ≤ (d - 10 * (k : ℚ)) * (4 * d + 4 * (k : ℚ)) :=
      mul_nonneg (sub_nonneg.mpr hc) (by positivity)
    have h2 : 0 ≤ (d - (k : ℚ)) * (k-1 : ℚ) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (k : ℚ)]
  linarith only [mul_nonneg hw he]

end PlantedMatchingFirstMoment
