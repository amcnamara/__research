import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-!
A real tensor estimate for the moments of independent measured groups.
The test array can have mixed signs and arbitrary support.
-/
namespace MeasuredGroups

open Finset

variable {I J X Y : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]

theorem tensor {d : ℕ} (hd : d ≠ 0) (A : I → X → ℝ) (B : J → Y → ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (left : ∀ w : X → ℝ, ∑ i, ((∑ x, A i x * w x)^2)^d ≤ a * (∑ x, w x^2)^d)
    (right : ∀ w : Y → ℝ, ∑ j, ((∑ y, B j y * w y)^2)^d ≤ b * (∑ y, w y^2)^d)
    (v : X → Y → ℝ) (hv : 0 < ∑ x, ∑ y, v x y ^ 2) :
    ∑ j, ∑ i, ((∑ x, A i x * ∑ y, B j y * v x y)^2)^d ≤
        a * b * (∑ x, ∑ y, v x y ^ 2)^d := by
  let u (x : X) := ∑ y, v x y ^ 2
  let total := ∑ x, u x
  let w (x : X) := u x / total
  let t (j : J) (x : X) := ∑ y, B j y * v x y
  let r (j : J) (x : X) := (t j x)^2 / u x
  have nn (x : X) : 0 ≤ u x := sum_nonneg fun _ _ => sq_nonneg _
  have pos : 0 < total := hv
  have wn (x : X) : 0 ≤ w x := div_nonneg (nn x) pos.le
  have wt : ∑ x, w x = 1 := by
    simp only [w, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ pos.ne'
  have rr (x : X) : ∑ j, (r j x)^d ≤ b := by
    by_cases he : u x = 0
    · simpa [r, he, zero_pow hd] using hb
    simp only [r, div_pow]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (pow_pos ((nn x).lt_of_ne (Ne.symm he)) _)]
    exact right (v x)
  have sc (j : J) : ∑ x, t j x ^ 2 = total * ∑ x, w x * r j x := by
    rw [mul_sum]
    refine sum_congr rfl ?_
    intro x _
    rw [← mul_assoc, show total * w x = u x from mul_div_cancel₀ _ pos.ne']
    by_cases he : u x = 0
    · have hz : ∀ y ∈ univ, v x y ^ 2 = 0 :=
        (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp he
      have hx (y : Y) : v x y = 0 := sq_eq_zero_iff.mp (hz y (mem_univ _))
      simp [he, t, hx]
    exact (mul_div_cancel₀ _ he).symm
  have avg : ∑ j, (∑ x, w x * r j x)^d ≤ b := by
    calc
      _ ≤ ∑ j, ∑ x, w x * r j x ^ d := by
        apply sum_le_sum
        intro j _
        exact (convexOn_pow (𝕜 := ℝ) d).map_sum_le
          (p := r j) (fun x _ => wn x) wt (fun x _ => div_nonneg (sq_nonneg _) (nn x))
      _ = ∑ x, w x * ∑ j, r j x ^ d := by rw [sum_comm]; simp_rw [mul_sum]
      _ ≤ ∑ x, w x * b := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (rr x) (wn x)
      _ = b := by rw [← sum_mul, wt, one_mul]
  calc
    _ ≤ ∑ j, a * (∑ x, t j x ^ 2)^d := sum_le_sum fun j _ => left (t j)
    _ = a * total^d * ∑ j, (∑ x, w x * r j x)^d := by
      simp_rw [sc, mul_pow, ← mul_assoc, ← mul_sum]
    _ ≤ a * total^d * b := mul_le_mul_of_nonneg_left avg (mul_nonneg ha (pow_nonneg pos.le _))
    _ = _ := by change a * total^d * b = a * b * total^d; ring

#print axioms tensor

end MeasuredGroups
