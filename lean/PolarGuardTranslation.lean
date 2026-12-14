import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Tactic.Ring

namespace PolarGuardTranslation

variable {K V : Type} [CommRing K] [AddCommGroup V] [Module K V]

def combine (B : LinearMap.BilinForm K V) (x y : K × V × K) : K × V × K :=
  (x.1*y.1, x.1 • y.2.1 + y.1 • x.2.1, x.1*y.2.2 + y.1*x.2.2 + B x.2.1 y.2.1)

variable (B : LinearMap.BilinForm K V)

theorem symmetric (sym : ∀ x y, B x y = B y x) (x y : K × V × K) :
    combine B x y = combine B y x := by
  simp only [combine, mul_comm y.1 x.1, add_comm (y.1 • _), sym y.2.1 x.2.1,
    add_comm (y.1*x.2.2)]

theorem associative (x y z : K × V × K) :
    combine B (combine B x y) z = combine B x (combine B y z) := by
  simp only [combine, Prod.mk.injEq, smul_add, smul_smul, map_add,
    LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  refine ⟨mul_assoc _ _ _, ?_, ?_⟩
  · rw [mul_comm z.1 x.1, mul_comm z.1 y.1]
    rw [add_assoc]
  · ring

theorem square (two : (2 : K) = 0) (alt : ∀ v, B v v = 0) (v : V) (b : K) :
    combine B (1,v,b) (1,v,b) = (1,0,0) := by
  have h : (1 : K) + 1 = 0 := by rw [one_add_one_eq_two, two]
  have hv : v + v = 0 := by simpa only [add_smul, one_smul, zero_smul] using
    (show ((1 : K) + 1) • v = (0 : K) • v by rw [h])
  have hb : b + b = 0 := by rw [← two_mul, two, zero_mul]
  simp only [combine, mul_one, one_mul, one_smul, hv, hb, alt, add_zero]

theorem translate (Q : V → K) (pol : ∀ x y, Q (x+y) = Q x + Q y + B x y)
    (x y : V) : combine B (1,x,Q x) (1,y,Q y) = (1,x+y,Q (x+y)) := by
  simp only [combine, one_mul, one_smul, add_comm y x, pol, add_comm (Q y) (Q x)]

#print axioms symmetric
#print axioms associative
#print axioms square
#print axioms translate

end PolarGuardTranslation
