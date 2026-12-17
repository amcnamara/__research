import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtract the mass clamped to one local point without increasing order. -/

namespace TheCostOfLeavingAnActivationPositive
variable {V : Type} [CommRing V] [Algebra ℝ V]

theorem subtract (P : V →ₗ[ℝ] ℝ) (W : Submodule ℝ V)
    (pos : ∀ f ∈ W, 0 ≤ P (f*f))
    (a : V) (incl : a ∈ W) (sq : a*a = a)
    (f : V) (ok : f ∈ W) (v : ℝ) (clamped : P (a*f) = P a * v) :
    0 ≤ P (f*f) - P a * (v*v) := by
  have t := pos _ (W.sub_mem ok (W.smul_mem v incl))
  simp only [sub_mul, mul_sub, mul_smul_comm, smul_mul_assoc, sq,
    mul_comm f a, map_sub, map_smul, smul_eq_mul, clamped] at t
  linarith

/-- Transport a zero norm through arbitrary sign factors on its side,
and against arbitrary other factors on the second side. -/
theorem through (P : V →ₗ[ℝ] ℝ) (W : Submodule ℝ V)
    (pos : ∀ f ∈ W, 0 ≤ P (f*f))
    (w u v : V) (unit : u*u = 1) (l : w*u ∈ W) (r : v ∈ W)
    (zero : P (w*w) = 0) : P (w * (u*v)) = 0 := by
  let b := w*u
  have zb : P (b*b) = 0 := by
    have e : b*b = w*w*(u*u) := by dsimp [b]; ring
    rw [e,unit,mul_one,zero]
  have bound (t : ℝ) : 0 ≤ P (v*v) + 2*t*P (b*v) := by
    have p := pos _ (W.add_mem r (W.smul_mem t l))
    change 0 ≤ P ((v+t • b)*(v+t • b)) at p
    simp only [add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
      mul_comm v b,map_add,map_smul,smul_eq_mul,zb] at p
    linarith
  rw [← mul_assoc]
  change P (b*v) = 0
  by_contra h
  have t := bound ((-1-P (v*v))/(2 * P (b*v)))
  rw [mul_assoc, mul_left_comm, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero h)] at t
  linarith

theorem gap (p A B C u a v w : ℝ)
    (nonneg : 0 ≤ p) (cap : a < A + C)
    (old : u ≤ (1-p)*A+p*a) (second : v ≤ B) (bands : w ≤ (1-p)*C)
    (attains : A+B+C ≤ u+v+w) :
    p = 0 ∧ u = A ∧ v = B ∧ w = C := by
  have e : p = 0 := by
    by_contra h
    have t := mul_lt_mul_of_pos_left cap (lt_of_le_of_ne nonneg (Ne.symm h))
    linarith
  subst p
  exact ⟨rfl,by linarith,by linarith,by linarith⟩

#print axioms subtract
#print axioms through
#print axioms gap
end TheCostOfLeavingAnActivationPositive
