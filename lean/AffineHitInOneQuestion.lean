import Mathlib

namespace AffineHitInOneQuestion

open Finset

variable {d : ℕ}

def ask (h z : Fin d → ZMod 2) := ∑ i, h i * z i

lemma complementary (b : ZMod 2) : b + 1 = 0 ↔ b ≠ 0 := by
  decide +revert

lemma balanced (z : Fin d → ZMod 2) (hz : z ≠ 0) (w : ℝ) :
    2 * (∑ h, if ask h z = 0 then 0 else w) = 2^d * w := by
  have : ∃ i, z i ≠ 0 := by
    by_contra! h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := this
  have hi' : z i = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hi
  let v : Fin d → ZMod 2 := fun j => if j = i then 1 else 0
  have add (h : Fin d → ZMod 2) : ask (h + v) z = ask h z + 1 := by
    simp [ask, Pi.add_apply, add_mul, sum_add_distrib, v, ite_mul, hi']
  let f : (Fin d → ZMod 2) → ℝ := fun h => if ask h z = 0 then 0 else w
  have flip (h) : f (h + v) = w - f h := by
    simp only [f, add, complementary]
    split_ifs <;> simp_all only [not_true_eq_false, sub_self, sub_zero]
  have e := Equiv.sum_comp (Equiv.addRight v) f
  simp only [Equiv.coe_addRight, flip, sum_sub_distrib] at e
  have c : (∑ _h : Fin d → ZMod 2, w) = 2^d * w := by
    simp [ZMod.card, Fintype.card_fun]
  rw [c] at e
  change 2 * (∑ h, f h) = _
  linarith

/-- A weighted identity. With full row rank, the nonempty miss restrictions
    on the right are hyperplanes, all with the same positive weight. -/
theorem disintegrate {X : Type} [Fintype X] (res : X → Fin d → ZMod 2) (a : X → ℝ) :
    2^d * ∑ x, a x =
       2^d * (∑ x, if res x = 0 then a x else 0) +
       2 * ∑ h, ∑ x, if ask h (res x) = 0 then 0 else a x := by
  rw [sum_comm (f := fun h x => if ask h (res x) = 0 then 0 else a x)]
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  by_cases hz : res x = 0
  · simp [hz, ask]
  · simp only [if_neg hz, mul_zero, zero_add, ← mul_sum]
    exact (balanced (res x) hz (a x)).symm

theorem expectedExtra (q : ℕ) : 4 * q ≤ 2 ^ (q+1) := by
  cases q with
  | zero => decide
  | succ n =>
    induction n with
    | zero => decide
    | succ n ih =>
      rw [pow_succ _ (n.succ + 1)]
      omega

/-- At rank q+1 the exponent above one dimension is q with
    probability 2^(-q-1). Rank three dominates the small moments. -/
theorem momentExtra (q : ℕ) (z : ℝ) (lo : 1 ≤ z) (hi : z ≤ 5/4) :
    8 * (z^q - 1) ≤ 2^(q+1) * (z^2-1) := by
  have sq : 1 ≤ z^2 := one_le_pow₀ lo
  match q with
  | 0 => simp only [pow_zero, sub_self, mul_zero]; exact mul_nonneg (by norm_num) (sub_nonneg.mpr sq)
  | 1 => norm_num; nlinarith [sq_nonneg (z-1)]
  | n+2 =>
    induction n with
    | zero => norm_num
    | succ n ih =>
      have step0 : 1 ≤ z^2 * (2-z) := by
        have h : z^2-z-1 ≤ 0 := by nlinarith
        nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr lo) h]
      have step : 1 ≤ z^(n+2) * (2-z) := by
        exact step0.trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ lo (by omega : 2 ≤ n+2)) (by linarith))
      rw [show n.succ+2 = n+2+1 by omega, pow_succ z, pow_succ (2 : ℝ) (n+2+1)]
      nlinarith

#print axioms disintegrate
#print axioms expectedExtra
#print axioms momentExtra

end AffineHitInOneQuestion
