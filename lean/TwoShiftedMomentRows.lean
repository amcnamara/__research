import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Tactic.LinearCombination

/- A pair of endpoints gives its sum and its one-step shift.
   If no annihilator exists, the second dual probe has binary output.
   Either it vanishes or its difference from the first one does. -/
namespace TwoShiftedMomentRows

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {x y : K} {c d : V}

theorem annihilate (h : x ≠ y) (M : V →ₗ[K] K)
    (b : M (c + d) = 0) (v : M (x • c + y • d) = 0) :
    M c = 0 ∧ M d = 0 := by
  simp only [map_add, map_smul, smul_eq_mul] at b v
  have hx : (x - y) * M c = 0 := by linear_combination v - y * b
  have hz := (mul_eq_zero.mp hx).resolve_left (sub_ne_zero.mpr h)
  exact ⟨hz, by simpa [hz] using b⟩

theorem binary (h : x ≠ y) (L M : V →ₗ[K] K)
    (a : L (c + d) = 0) (b : M (c + d) = 0)
    (u : L (x • c + y • d) = 1)
    (v : M (x • c + y • d) = 0 ∨ M (x • c + y • d) = 1) :
    (M c = 0 ∧ M d = 0) ∨ (M c = L c ∧ M d = L d) := by
  rcases v with v | v
  · exact Or.inl (annihilate h M b v)
  · right
    have hs : (M-L) (c + d) = 0 := by simp [a,b]
    have ht : (M-L) (x • c + y • d) = 0 := by simp [u,v]
    simpa only [LinearMap.sub_apply, sub_eq_zero] using annihilate h (M-L) hs ht

#print axioms annihilate
#print axioms binary
end TwoShiftedMomentRows
