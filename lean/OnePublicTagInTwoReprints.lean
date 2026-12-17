import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod

/- Steering an independent uniform challenge into the sum of the old
   masks. There can be a different right inverse for every output label.
   The fake comparison toggles the tag consistently on both prints. -/
namespace OnePublicTagInTwoReprints
open Finset

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W]

/-- The public map to the aggregate and the layout-dependent lift. -/
def exchange (total : V →+ W) (lift : W →+ V)
    (sectionLaw : ∀ p, total (lift p) = p) : V × W ≃ V × W where
  toFun := fun (r, p) => (r + lift (p - total r), total r)
  invFun := fun (r, p) => (r + lift (p - total r), total r)
  left_inv := by
    rintro ⟨r, p⟩
    simp only [map_add, sectionLaw, add_sub_cancel]
    simp [add_assoc, ← map_add]
  right_inv := by
    rintro ⟨r, p⟩
    simp only [map_add, sectionLaw, add_sub_cancel]
    simp [add_assoc, ← map_add]

theorem assigned (total : V →+ W) (lift : W →+ V)
    (law : ∀ p, total (lift p) = p) (s : V × W) :
    total (exchange total lift law s).1 = s.2 := by
  simp [exchange, law]

def sign (b : Bool) : ℤ := if b then -1 else 1

/-- lhs is the sum of twice the real excess over a shared fair tag.
    The indicator for which supports were reported is part of the score. -/
theorem joint [Fintype V] [Fintype W] {I : Type*} [Fintype I]
    (total : V →+ W) (lift : I → W →+ V)
    (law : ∀ i p, total (lift i p) = p)
    (bit : W → Bool) (score : I → V → Bool → ℤ) :
    (∑ i, ∑ s : V × W, (2 * score i s.1 (bit (total s.1)) -
        score i s.1 false - score i s.1 true)) =
    ∑ i, ∑ s : V × W, sign (bit s.2) *
        (score i (exchange total (lift i) (law i) s).1 false -
         score i (exchange total (lift i) (law i) s).1 true) := by
  refine sum_congr rfl fun i _ => ?_
  rw [← (exchange total (lift i) (law i)).sum_comp
    (fun s => (2 * score i s.1 (bit (total s.1)) - score i s.1 false - score i s.1 true))]
  refine sum_congr rfl fun s _ => ?_
  rw [assigned]
  cases bit s.2 <;> simp [sign] <;> omega

#print axioms exchange
#print axioms assigned
#print axioms joint
end OnePublicTagInTwoReprints
