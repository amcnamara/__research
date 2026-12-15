import Mathlib

/-! A common report defines the real axis.  Positive and negative reports
use opposite half planes.  Complex work is viewed over the reals. -/
namespace SignedPhaseProjection
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rem (a x : E) := x - ⟪a, x⟫ • a

def phase (a x : E) (s : Bool) : ℂ :=
  ⟨⟪a, x⟫, if s then ‖rem a x‖ else -‖rem a x‖⟩

theorem orth (a x y : E) (ha : ‖a‖ = 1) :
    ⟪rem a x, rem a y⟫ = ⟪x,y⟫ - ⟪a,x⟫ * ⟪a,y⟫ := by
  unfold rem
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm a x, real_inner_self_eq_norm_sq, ha]
  ring

theorem unit (a x : E) (ha : ‖a‖ = 1) (hx : ‖x‖ = 1) (s : Bool) :
    Complex.normSq (phase a x s) = 1 := by
  have h := orth a x x ha
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hx] at h
  cases s <;> simp [Complex.normSq_apply, phase] <;> nlinarith

theorem common (a : E) (ha : ‖a‖ = 1) (s : Bool) :
    phase a a s = 1 := by
  apply Complex.ext <;> simp [phase, rem, real_inner_self_eq_norm_sq, ha]

theorem edge (a x y : E) (ha : ‖a‖ = 1) :
    (phase a x true).re * (phase a y false).re +
      (phase a x true).im * (phase a y false).im ≤ ⟪x,y⟫ := by
  have h := (abs_le.mp (abs_real_inner_le_norm (rem a x) (rem a y))).1
  rw [orth a x y ha] at h
  simp only [phase, if_true, Bool.false_eq_true, if_false]
  linarith

#print axioms orth
#print axioms unit
#print axioms common
#print axioms edge
end SignedPhaseProjection
