import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/- A is a space of simultaneous shifts and V is a table of coefficients.
   For one fixed challenge, its insertion is a bijection for each shift.
   The untouched directions are chosen only on the resulting print. -/
namespace SelectingUntouchedMeasurementsAtTheTruePair
open Finset

variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A]

def sign (b : Bool) : ℤ := if b then -1 else 1

/-- The selected subspace can be different at every observed print.
    The weight is its index. The complement of the true tag acts by a
    simultaneous flip on exactly the eligible directions. -/
theorem selection (refresh : A → V ≃ V) (keep : V → Finset A) (w : V → ℤ)
    (indexLaw : ∀ v, w v * ((keep v).card : ℤ) = (Fintype.card A : ℤ))
    (b : Bool) (realScore : V → ℤ) (flipped : V → A → ℤ)
    (test : A → V → Bool → ℤ)
    (realLaw : ∀ a v, a ∈ keep (refresh a v) →
      test a v b = realScore (refresh a v))
    (flipLaw : ∀ a v, a ∈ keep (refresh a v) →
      test a v (!b) = flipped (refresh a v) a) :
    (∑ v, ((Fintype.card A : ℤ) * realScore v -
      w v * (∑ a ∈ keep v, flipped v a))) =
    ∑ a, ∑ v, if a ∈ keep (refresh a v) then
      w (refresh a v) * (sign b * (test a v false - test a v true))
      else 0 := by
  let g (a : A) (v : V) :=
    if a ∈ keep v then w v * (realScore v - flipped v a) else (0 : ℤ)
  have per (v : V) :
      (Fintype.card A : ℤ) * realScore v - w v * (∑ a ∈ keep v, flipped v a) =
        ∑ a, g a v := by
    simp only [g, ← sum_filter]
    rw [show univ.filter (fun a => a ∈ keep v) = keep v by ext; simp]
    rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub,
        ← mul_assoc, indexLaw]
  simp_rw [per]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← (refresh a).sum_comp (g a)]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : a ∈ keep (refresh a v)
  · simp only [g, if_pos h, ← realLaw a v h, ← flipLaw a v h]
    cases b <;> simp [sign, sub_eq_add_neg, add_comm]
  · simp [g, h]

#print axioms selection
end SelectingUntouchedMeasurementsAtTheTruePair
