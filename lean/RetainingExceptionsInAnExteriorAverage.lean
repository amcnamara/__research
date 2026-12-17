import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Flipping the derivative at one fixed shift.
The exceptional shifts retain the original sign pointwise. -/

open Finset
namespace RetainedExterior

variable {I J : Type*} [Fintype I] [Fintype J]

theorem cancel (f : I → ℝ) (p : Equiv.Perm I) (h : ∀ i, f (p i) = - f i) :
    ∑ i, f i = 0 := by
  have := Equiv.sum_comp p f
  simp_rw [h, sum_neg_distrib] at this
  linarith

/-- x indexes outside initial values, w the common linear replacements.
g is the product of the two kept signs including all unchanged factors.
a and b are the old and replaced factors for the omitted rank. -/
theorem replace (g a : I → ℝ) (b : J → ℝ)
    (hc : ((∀ x, a x = 1) ∧ (∀ w, b w = 1)) ∨
     ((∃ p : Equiv.Perm I, ∀ x, g (p x) = g x ∧ a (p x) = -a x) ∧
      (∃ p : Equiv.Perm J, ∀ w, b (p w) = -b w))) :
    (Fintype.card J : ℝ) * (∑ x, g x * a x) = ∑ x, ∑ w, g x * b w := by
  rcases hc with ⟨ha,hb⟩ | ⟨⟨p,hp⟩,⟨q,hq⟩⟩
  · simp [ha,hb, mul_sum]
  · have hx := cancel (fun x => g x * a x) p (by
      intro x
      change g (p x) * a (p x) = -(g x * a x)
      rw [(hp x).1,(hp x).2, mul_neg])
    have hw := cancel b q hq
    simp_rw [hx, ← mul_sum, hw, mul_zero, sum_const_zero]

omit [Fintype I] in
theorem motion (f r s : I → ℝ) (x y : I)
    (hr : ∀ i, r i * r i = 1) (hs : ∀ i, s i * s i = 1)
    (hx : r x = r y) (hy : s x = s y) :
    (f x * r x) * (f y * r y) = (f x * s x) * (f y * s y) := by
  rw [hx, hy, mul_mul_mul_comm (f x), hr y, mul_mul_mul_comm (f x) (s y), hs y]

#print axioms cancel
#print axioms replace
#print axioms motion

end RetainedExterior
