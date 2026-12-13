import Std

namespace PrismFourLegPivot

def passes (w : Nat → Int) :=
  w 0 * w 15 + w 5 * w 10 = w 3 * w 12 + w 6 * w 9

def evenMask (p : Nat) :=
  p = 0 ∨ p = 3 ∨ p = 5 ∨ p = 6 ∨ p = 9 ∨ p = 10 ∨ p = 12 ∨ p = 15

/-- A local leg reversal at any even pivot preserves the four-terminal identity. -/
theorem rebase (w : Nat → Int) (h : passes w) (p : Nat) (hp : evenMask p) :
    passes (fun i => w (p ^^^ i)) := by
  unfold passes at h
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change w 0 * w 15 + w 5 * w 10 =
        w 3 * w 12 + w 6 * w 9
    simpa only [Int.mul_comm, Int.add_comm] using h
  · change w 3 * w 12 + w 6 * w 9 =
        w 0 * w 15 + w 5 * w 10
    simpa only [Int.mul_comm, Int.add_comm] using h.symm
  · change w 5 * w 10 + w 0 * w 15 =
        w 6 * w 9 + w 3 * w 12
    simpa only [Int.mul_comm, Int.add_comm] using h
  · change w 6 * w 9 + w 3 * w 12 =
        w 5 * w 10 + w 0 * w 15
    simpa only [Int.mul_comm, Int.add_comm] using h.symm
  · change w 9 * w 6 + w 12 * w 3 =
        w 10 * w 5 + w 15 * w 0
    simpa only [Int.mul_comm, Int.add_comm] using h.symm
  · change w 10 * w 5 + w 15 * w 0 =
        w 9 * w 6 + w 12 * w 3
    simpa only [Int.mul_comm, Int.add_comm] using h
  · change w 12 * w 3 + w 9 * w 6 =
        w 15 * w 0 + w 10 * w 5
    simpa only [Int.mul_comm, Int.add_comm] using h.symm
  · change w 15 * w 0 + w 10 * w 5 =
        w 12 * w 3 + w 9 * w 6
    simpa only [Int.mul_comm, Int.add_comm] using h

/-- With no legs entering the inner vertices the three pairings have signs +, −, +. -/
theorem inner_pairings (w : Nat → Int) (h : passes w) (p : Nat) (hp : evenMask p) :
    w (p ^^^ 3) * w (p ^^^ 12) - w (p ^^^ 5) * w (p ^^^ 10)
      + w (p ^^^ 6) * w (p ^^^ 9) = w p * w (p ^^^ 15) := by
  have h' := rebase w h p hp
  unfold passes at h'
  simp only [Nat.xor_zero] at h'
  omega

#print axioms inner_pairings

end PrismFourLegPivot
