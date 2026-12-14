import Mathlib.Tactic

/-! The translation argument for base-linear maps on a dense evaluation set. -/

namespace RigidityFromTranslatedEvaluationPairs

variable {F : Type*} [Field F]

theorem pair {a b c d x y t h : F}
    (left : a*x + b = y * (c*x + d))
    (right : a*(x+t) + b = (y+h) * (c*(x+t) + d)) :
    h * ((c*x+d) * (c*(x+t)+d)) = t*(a*d-b*c) := by
  linear_combination (c*(x+t)+d) * left - (c*x+d) * right

theorem flat {c d e x y z : F}
    (hx : (c*x+d)*(c*(x+1)+d) = e)
    (hy : (c*y+d)*(c*(y+1)+d) = e)
    (hz : (c*z+d)*(c*(z+1)+d) = e)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    c = 0 := by
  by_contra nc
  have diff (i j : F)
      (h : (c*i+d)*(c*(i+1)+d) = e)
      (g : (c*j+d)*(c*(j+1)+d) = e)
      (ne : i ≠ j) : c*(i+j+1)+2*d = 0 := by
    have hz' : (c*(i-j))*(c*(i+j+1)+2*d) = 0 := by linear_combination h-g
    exact (mul_eq_zero.mp hz').resolve_left (mul_ne_zero nc (sub_ne_zero.mpr ne))
  have h : c * (x-z) = 0 := by
    linear_combination diff x y hx hy hxy - diff y z hy hz hyz
  exact (mul_ne_zero nc (sub_ne_zero.mpr hxz)) h

/-- Three different starts for the base step and one generator step
    force the same generator increment. No adjacency order is needed. -/
theorem sameStep {c d e x y z u t h : F}
    (hx : (c*x+d)*(c*(x+1)+d) = e)
    (hy : (c*y+d)*(c*(y+1)+d) = e)
    (hz : (c*z+d)*(c*(z+1)+d) = e)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (ht : h*((c*u+d)*(c*(u+t)+d)) = t*e) (he : e ≠ 0) :
    h = t := by
  have hc := flat hx hy hz hxy hyz hxz
  subst c
  simp only [zero_mul, zero_add] at hx ht
  rw [hx] at ht
  exact mul_right_cancel₀ he ht

/-- After at most one root and one incomplete low-digit square are
    removed, deleting two further starts cannot leave an independent
    subset of the cycles of length three or five. -/
theorem dense (d q n starts : ℕ) (hd : 66 ≤ d) (hq : q = 3 ∨ q = 5)
    (hsize : 127*d ≤ n+26)
    (hcycle : q*n ≤ (q/2)*(256*d)+q*starts) : 3 ≤ starts := by
  rcases hq with rfl | rfl <;> omega

#print axioms pair
#print axioms flat
#print axioms sameStep
#print axioms dense
end RigidityFromTranslatedEvaluationPairs
