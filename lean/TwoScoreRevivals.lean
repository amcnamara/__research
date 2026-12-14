import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

namespace TwoScoreRevivals

-- Trap the phases at the single frequency and the trace of the pair.
theorem trace_obstruction {R : Type} [CommMonoid R]
    (x y z d e u v : R) (hf : x^89 = (y*z)^30)
    (hx : x*d = e) (hy : (y*z)*u = v) :
    e^89*u^30 = d^89*v^30 := by
  rw [← hx, ← hy, mul_pow, mul_pow, hf]
  ac_rfl

-- The determinant is a real multiple of the product of the two
-- amplitudes in a real eigenframe (provided by the spectral calculation).
theorem determinant {R : Type} [CommRing R] (a b c d y z l m : R) :
    (a*y+b*z)*(c*l*y+d*m*z) - (c*y+d*z)*(a*l*y+b*m*z) =
        (a*d-b*c)*(m-l)*y*z := by ring

def D (w u : ZMod 89) : ZMod 89 :=
  (w-1)*(2*u^2-w*u^4)+(60*(1+w^2)-4*w)*u^3

def slot (w r i d : ZMod 89) : Prop :=
  64+w*r*(1+i) ≠ 0 ∧ d*(64+w*r*(1+i)) = 64-r*(1+i)

theorem roots :
    (64 : ZMod 89)^2 = 2 ∧ (55 : ZMod 89)^2 = -1 ∧
    (62 : ZMod 89)^2 * 87 = 55 ∧
    (55 : ZMod 89)*134217728 = 3124503 ∧
    (87 : ZMod 89)*33554432 = 780069 ∧
    (134217728 : ZMod 89) ≠ 0 ∧ (33554432 : ZMod 89) ≠ 0 := by decide

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem hot : slot 55 1 55 77 ∧ slot 55 1 (-55) 44 ∧
    D 55 77 = 51 ∧ D 55 44 = 58 ∧
    (44 : ZMod 89)^89 * D 55 77 ^30 - 77^89 * D 55 44 ^30 = 45 := by
  unfold slot D
  decide

theorem cold : slot 87 62 55 57 ∧ slot 87 62 (-55) 37 ∧
    D 87 57 = 7 ∧ D 87 37 = 27 ∧
    (37 : ZMod 89)^89 * D 87 57 ^30 - 57^89 * D 87 37 ^30 = 69 := by
  unfold slot D
  decide

#print axioms trace_obstruction
#print axioms determinant
#print axioms roots
#print axioms hot
#print axioms cold

end TwoScoreRevivals
