import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace EmptyWires

open Finset

variable {I : Type*}

/-- Each selected dead name needs one use unless it is the output.
A use propagating death backward can pay for at most one extra exposure,
at a gate actually being released. Count wires even under sharing. -/
theorem bill (S : Finset I) (wire : I → I → ℕ)
    (dead out front release : I → ℕ)
    (uses : ∀ i ∈ S, dead i ≤ (∑ j ∈ S, wire i j) + out i)
    (room : ∀ j ∈ S, front j + (∑ i ∈ S, wire i j) ≤ dead j + release j) :
    (∑ i ∈ S, front i) ≤ (∑ i ∈ S, release i) + ∑ i ∈ S, out i := by
  have a := Finset.sum_le_sum uses
  have b := Finset.sum_le_sum room
  rw [Finset.sum_add_distrib] at a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at b
  have w : (∑ j ∈ S, ∑ i ∈ S, wire i j) = ∑ i ∈ S, ∑ j ∈ S, wire i j :=
    Finset.sum_comm
  omega

/-- Lost slots include a source with empty trace, and in the combined
budget a unary continuation with a second live input. Excess counts
additional actual uses of dead gates. -/
theorem balance (S : Finset I) (wire : I → I → ℕ)
    (dead out front release lost excess : I → ℕ)
    (uses : ∀ i ∈ S, dead i + excess i = (∑ j ∈ S, wire i j) + out i)
    (room : ∀ j ∈ S, front j + (∑ i ∈ S, wire i j) + lost j = dead j + release j) :
    (∑ i ∈ S, front i) + (∑ i ∈ S, lost i) + (∑ i ∈ S, excess i) =
      (∑ i ∈ S, release i) + ∑ i ∈ S, out i := by
  have a := Finset.sum_congr (rfl : S = S) uses
  have b := Finset.sum_congr (rfl : S = S) room
  simp only [Finset.sum_add_distrib] at a b
  have w : (∑ j ∈ S, ∑ i ∈ S, wire i j) = ∑ i ∈ S, ∑ j ∈ S, wire i j :=
    Finset.sum_comm
  omega

theorem separate (p released oldOr oldAnd out : ℕ) (hit : 1 ≤ p) (root : out ≤ 1)
    (account : p ≤ released + out) (paid : released ≤ oldOr) :
    oldAnd + (oldOr - released + (p - 1)) + (1 - out) ≤ oldAnd + oldOr := by
  omega

#print axioms bill
#print axioms balance
#print axioms separate

end EmptyWires
