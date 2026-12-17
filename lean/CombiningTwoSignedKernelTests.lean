import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-!
A symmetric signed form and a positive form. The real and imaginary
equations at coefficient i give precisely the common real kernel.
-/

namespace CombiningTwoSignedKernelTests

theorem pair {V : Type} (z p : V → V → ℝ)
    (sym : ∀ x y, z x y = z y x)
    (pos : ∀ x, 0 ≤ p x x)
    (kill : ∀ x, p x x = 0 → ∀ v, p x v = 0)
    (x y : V) (re : ∀ v, z x v = p y v)
    (im : ∀ v, z y v = -p x v) :
    (∀ v, z x v = 0 ∧ p x v = 0) ∧
    (∀ v, z y v = 0 ∧ p y v = 0) := by
  have h := sym x y
  rw [re,im] at h
  have hx := kill x (by linarith [pos x,pos y])
  have hy := kill y (by linarith [pos x,pos y])
  constructor <;> intro v <;> simp [re,im,hx,hy]

theorem cancel {V : Type} (z p : V → V → ℝ)
    (zs : ∀ x y, z x y = z y x) (ps : ∀ x y, p x y = p y x)
    (x y : V) (a b : ℝ) (ne : a ≠ b)
    (ha : ∀ v, z x v + a * (p x v - z x v) = 0)
    (hb : ∀ v, z y v + b * (p y v - z y v) = 0) :
    z x y = 0 ∧ p x y = 0 := by
  have u := ha y
  have v := hb x
  rw [zs y x,ps y x] at v
  have e : (a-b) * (p x y-z x y) = 0 := by rw [sub_mul]; linarith
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ne))
  rw [eq,sub_self,mul_zero,add_zero] at u
  exact ⟨u,eq.trans u⟩

#print axioms pair
#print axioms cancel
end CombiningTwoSignedKernelTests
