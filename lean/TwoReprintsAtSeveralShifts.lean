import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

/- Test several bits of one spectral direction. Clearing the binary
   averaging factors leaves a sum of paired probes, each shifting just
   the second argument by a subset sum. -/
namespace TwoReprintsAtSeveralShifts

open Finset

variable {V I : Type*} [Fintype V] [Fintype I] [Add V] [DecidableEq I]

def applyTests (f : V → ℚ) : List (V × ℚ) → V → ℚ
  | [], x => f x
  | (v, s) :: rest, x =>
      applyTests f rest x + s * applyTests f rest (x + v)

def gain (χ : V → ℚ) : List (V × ℚ) → ℚ
  | [] => 1
  | (v, s) :: rest => (1 + s * χ v) * gain χ rest

variable (χ : I → V → ℚ) (c : I → ℚ) (f : V → ℚ)
    (mul : ∀ i x d, χ i (x + d) = χ i x * χ i d)
    (orth : ∀ i j, (∑ x, χ i x * χ j x) =
      if i = j then (Fintype.card V : ℚ) else 0)
    (rebuild : ∀ x, f x = ∑ i, c i * χ i x)

omit [Fintype V] [DecidableEq I] in
include rebuild mul in
theorem filtered (ts : List (V × ℚ)) (x : V) :
    applyTests f ts x = ∑ i, c i * gain (χ i) ts * χ i x := by
  induction ts generalizing x with
  | nil => simp [applyTests, gain, rebuild]
  | cons vs ts ih =>
    obtain ⟨v, s⟩ := vs
    rw [applyTests, ih, ih, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [gain, mul]
    ring

omit [Add V] in
include rebuild orth in
theorem oneCoefficient (j : I) :
    (∑ x, f x * χ j x) = c j * (Fintype.card V : ℚ) := by
  simp_rw [rebuild, Finset.sum_mul]
  rw [sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, orth]
  simp

include rebuild orth mul in
theorem paired (ts : List (V × ℚ)) :
    (∑ x, f x * applyTests f ts x) =
      (Fintype.card V : ℚ) * ∑ i, c i ^ 2 * gain (χ i) ts := by
  simp_rw [filtered χ c f mul rebuild, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h (x : V) : f x * (c i * gain (χ i) ts * χ i x) =
      c i * gain (χ i) ts * (f x * χ i x) := by ring
  simp_rw [h, ← Finset.mul_sum, oneCoefficient χ c f orth rebuild]
  ring

#print axioms filtered
#print axioms oneCoefficient
#print axioms paired

end TwoReprintsAtSeveralShifts
