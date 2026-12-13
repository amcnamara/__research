import SwappingCubicSatLabels

/-! Two necessary consequences of a second numbered chart.
With the residue class modulo three fixed, the first step has spacing k
and the rival runs have length t. At equal sizes apply the two square
maps to a spanning list of field values at the polynomial generator.
-/

namespace NumberedCubicFieldSizes
open ShortParity SwappingCubicSatLabels

theorem shortRun (a k t : Nat) (short : 2*k < t) :
    a/t = (a+k)/t ∨ (a+k)/t = (a+k+k)/t := by
  have rem := Nat.mod_lt a (show 0 < t by omega)
  have div := Nat.div_add_mod a t
  rw [Nat.mul_comm t] at div
  by_cases first : a+k < (a/t+1)*t
  · apply Or.inl
    exact (Nat.div_eq_of_lt_le (by omega) first).symm
  · apply Or.inr
    have lower := Nat.le_of_not_gt first
    have upper : a+k+k < (a/t+1+1)*t := by
      simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul]
      omega
    exact (Nat.div_eq_of_lt_le lower (by omega)).trans
      (Nat.div_eq_of_lt_le (by omega) upper).symm

theorem alternating (a k t : Nat) (short : 2*k < t) (w : Nat → Bool)
    (first : w (a/t) = false) (middle : w ((a+k)/t) = true)
    (last : w ((a+k+k)/t) = false) : False := by
  rcases shortRun a k t short with eq | eq
  · rw [eq, middle] at first
    contradiction
  · rw [eq, last] at middle
    contradiction

theorem sameSquare {m n : Nat} (A : Fin m → Mask n)
    (full : ∀ x, Span A x)
    (s t : Mask n → Mask n)
    (sz : s emptyMask = emptyMask) (tz : t emptyMask = emptyMask)
    (sa : ∀ x y, s (sx x y) = sx (s x) (s y))
    (ta : ∀ x y, t (sx x y) = sx (t x) (t y))
    (address : ∀ j, s (A j) = t (A j)) (x : Mask n) :
    s x = t x := by
  have covered := full x
  induction covered with
  | nil => rw [sz, tz]
  | gen j => exact address j
  | add _ _ u v => rw [sa, ta, u, v]

#print axioms shortRun
#print axioms alternating
#print axioms sameSquare
end NumberedCubicFieldSizes
