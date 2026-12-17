import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/- Two independent reprints at the same side data. The phase can be a
   different character for every side. Clear all averaging factors. -/
namespace AligningPrivateAddressSigns
open Finset

variable {U V : Type*} [AddCommGroup U] [Fintype U] [Fintype V]

omit [Fintype V] in
theorem paired (f c : U → ℚ) (hom : ∀ i j, c (i+j) = c i * c j)
    (unit : ∀ i, c i^2 = 1) :
    (∑ d, (∑ u, f u * f (u+d)) * c d) = (∑ u, f u * c u)^2 := by
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft u) (fun w => f w * c w), mul_sum]
  refine sum_congr rfl fun d _ => ?_
  rw [Equiv.coe_addLeft, hom]
  calc
    _ = (f u * f (u+d) * c d) * (c u)^2 := by rw [unit, mul_one]
    _ = _ := by ring

theorem withSides (f c : V → U → ℚ)
    (hom : ∀ v i j, c v (i+j) = c v i * c v j)
    (unit : ∀ v i, c v i^2 = 1) :
    (∑ d, ∑ v, (∑ u, f v u * f v (u+d)) * c v d) =
    ∑ v, (∑ u, f v u * c v u)^2 := by
  rw [sum_comm]
  exact sum_congr rfl fun v _ => paired (f v) (c v) (hom v) (unit v)

variable {W : Type*}

theorem shifted (f : V → U → ℚ) (α : U → ℚ)
    (αmul : ∀ i j, α (i+j) = α i * α j)
    (αunit : ∀ i, (α i)^2 = 1)
    (β : W → V → ℚ) (L : U → W) (b : V → U → ℚ)
    (mul : ∀ v i j, b v (i+j) = b v i * b v j)
    (unit : ∀ v i, b v i^2 = 1)
    (transpose : ∀ i v, β (L i) v = b v i) :
    (∑ d, (∑ v, (∑ u, f v u * f v (u+d)) * β (L d) v) * α d) =
    ∑ v, (∑ u, f v u * (b v u * α u))^2 := by
  have hm (v : V) (i j : U) : b v (i+j) * α (i+j) =
      b v i * α i * (b v j * α j) := by rw [mul, αmul]; ring
  have hu (v : V) (i : U) : (b v i * α i)^2 = 1 := by
    rw [mul_pow, unit, αunit, mul_one]
  rw [← withSides f (fun v u => b v u * α u) hm hu]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [transpose, mul_assoc]

#print axioms paired
#print axioms withSides
#print axioms shifted
end AligningPrivateAddressSigns
