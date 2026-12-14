import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OneIncidentPair

-- Orthogonal responses at the two ends. The two external attenuations
-- can be arbitrarily different, including their signs.
theorem edge (s u v a b c d : ℝ) (hu : a^2+b^2 ≤ 1) (hv : c^2+d^2 ≤ 1) :
    (s*(u*b*c+v*a*d))^2 ≤ s^2*(u^2+v^2) := by
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
  have hu' : a^2 ≤ 1 := by nlinarith [sq_nonneg b]
  have hb' : b^2 ≤ 1 := by nlinarith [sq_nonneg a]
  have h : (u*b)^2+(v*a)^2 ≤ u^2+v^2 := by
    rw [mul_pow, mul_pow]
    nlinarith [mul_le_mul_of_nonneg_left hb' (sq_nonneg u),
      mul_le_mul_of_nonneg_left hu' (sq_nonneg v)]
  have hp : 0 ≤ (u*b)^2+(v*a)^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith [sq_nonneg (u*b*d-v*a*c), mul_le_mul_of_nonneg_left hv hp]

def zero : List ℝ → ℝ
  | [] => 1
  | p :: ps => (1-p)*zero ps

-- Sum of p_i times the product of (1-p_j) over the other entries.
def one : List ℝ → ℝ
  | [] => 0
  | p :: ps => p*zero ps + (1-p)*one ps

theorem site (xs : List ℝ) (h : ∀ p ∈ xs, 0 ≤ p ∧ p ≤ 1) :
    0 ≤ zero xs ∧ 0 ≤ one xs ∧ zero xs + one xs ≤ 1 := by
  induction xs with
  | nil => simp [one, zero]
  | cons p ps ih =>
    obtain ⟨hp,hq⟩ := h p (List.mem_cons_self ..)
    obtain ⟨hz,ho,hs⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
    have hn := sub_nonneg.mpr hq
    simp only [one, zero]
    exact ⟨mul_nonneg hn hz, add_nonneg (mul_nonneg hp hz) (mul_nonneg hn ho),
      by nlinarith [mul_nonneg hp ho]⟩

theorem cost (q v g m : ℝ) (hq : q ≥ 59522 - 1.041) (hv : v ≥ 0)
    (hr : v^2*(30*q) ≤ 1) (hg : g ≤ 0.457) (hm : 2.8171 ≤ m) :
    2.8145 < m - 30*g/4*v - 29/(32*q) ∧
    2.8135*59522/q < 2.81355 := by
  have hs : v ≤ 0.00075 := by
    have hh := mul_le_mul_of_nonneg_left hq (sq_nonneg v)
    nlinarith [sq_nonneg (v-0.00075)]
  have hp : 0 < q := by linarith
  have hj : 29/(32*q) < 0.000016 := (div_lt_iff₀ (by linarith : 0 < 32*q)).mpr (by linarith)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hg hv]
  · exact (div_lt_iff₀ hp).mpr (by linarith)

#print axioms edge
#print axioms site
#print axioms cost
end OneIncidentPair
