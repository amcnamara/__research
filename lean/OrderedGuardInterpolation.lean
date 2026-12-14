import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- Work in the convolution ring. Old guard subsets are added by symmetric
   difference. P evaluated on subsets is multiplicative because every
   selected factor has square one. O gives the concrete basis responses. -/
namespace OrderedGuardInterpolation

variable {R S Ω : Type} [CommRing R] [Add S]

def mix (t u : R) := (1 - t) + t * u

theorem square (two : (2 : R) = 0) (t u : R) (hu : u ^ 2 = 1) :
    mix t u ^ 2 = 1 := by
  unfold mix
  calc
    _ = 1 + t^2 * (u^2 - 1) + 2 * (t^2 - t + t * u - t^2 * u) := by ring
    _ = 1 := by rw [hu, two]; ring

theorem removeEnabled (two : (2 : R) = 0) (t u p : R) (hu : u ^ 2 = 1) :
    p * mix t u * mix t u = p := by
  rw [mul_assoc, ← pow_two, square two t u hu, mul_one]

theorem shared (A : Finset Ω) (w : Ω → R) (O : Ω → S → R) (P : S → R)
    (hm : ∀ s a, P (s + a) = P s * P a)
    (hw : ∀ s, ∑ z ∈ A, w z * O z s = P s) (s a : S) (t X : R) :
    ∑ z ∈ A, ((1-t) * w z * O z s + t * w z * X * O z (s+a)) =
      P s * mix t (X * P a) := by
  calc
    _ = (1-t) * (∑ z ∈ A, w z * O z s) + (t * X) * (∑ z ∈ A, w z * O z (s+a)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by rw [hw, hw, hm]; unfold mix; ring

#print axioms square
#print axioms removeEnabled
#print axioms shared
end OrderedGuardInterpolation
