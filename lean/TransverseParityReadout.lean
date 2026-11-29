import NoisyGaugedParityQueries

namespace TransverseParityReadout

open NoisyGaugedParityQueries

/-- For each observed record, choose the more likely endpoint parity.
The unnormalized signed advantage sums the absolute differences. -/
def gap : List BitMass → Nat
  | [] => 0
  | p :: ps => (character p).natAbs + gap ps

def joined : List BitMass → List BitMass → List BitMass
  | [], _ => []
  | p :: ps, qs => qs.map (xorMass p) ++ joined ps qs

private theorem gapAppend (ps qs : List BitMass) : gap (ps ++ qs) = gap ps + gap qs := by
  induction ps with
  | nil => simp [gap]
  | cons p ps ih => simp [gap, ih, Nat.add_assoc]

private theorem gapOne (p : BitMass) (qs : List BitMass) :
    gap (qs.map (xorMass p)) = (character p).natAbs * gap qs := by
  induction qs with
  | nil => simp [gap]
  | cons q qs ih => simp [gap, xorCharacter, Int.natAbs_mul, ih, Nat.mul_add]

/-- Optimal parity correlation multiplies across independent cut observations. -/
theorem joinedGap (ps qs : List BitMass) : gap (joined ps qs) = gap ps * gap qs := by
  induction ps with
  | nil => simp [joined, gap]
  | cons p ps ih => simp [joined, gapAppend, gapOne, ih, gap, Nat.add_mul]

private theorem sumCap (items : List Nat) (top : Nat) (h : ∀ x ∈ items, x ≤ top) :
    items.sum ≤ items.length * top := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    have first := h x (by simp)
    have rest := ih (fun v hv => h v (by simp [hv]))
    simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add first rest

/-- Clear a common denominator in the two parts of a decreasing geometric
sum. The upper-index tail has no more than its share of the total mass. -/
theorem orderedTail (before after : List Nat)
    (h : ∀ a ∈ before, ∀ b ∈ after, b ≤ a) :
    before.length * after.sum ≤ after.length * before.sum := by
  induction before with
  | nil => simp
  | cons a rest ih =>
    have first := sumCap after a (h a (by simp))
    have shorter := ih (fun v hv => h v (by simp [hv]))
    simpa [Nat.succ_mul, Nat.mul_add, Nat.add_comm] using Nat.add_le_add first shorter

#print axioms joinedGap
#print axioms orderedTail

end TransverseParityReadout
