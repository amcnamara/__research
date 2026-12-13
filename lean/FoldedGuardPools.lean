import Std

/- Distances in the signed guard's two ordered filler lists. -/
namespace FoldedGuardPools

/-- Zero-based slot at rank i of the sorted list with the first two entries
    tripled and every later entry doubled. Used only at ranks below 2t+2. -/
def site (i : Nat) := if i < 3 then 0 else if i < 6 then 1 else i / 2 - 1

def col (d i : Nat) := if i < d then i else i - d

/-- The two destinations cannot imitate a consecutive pair in the exit chain.
    Unless we touch the pinned seam, the folded columns differ by at most one. -/
theorem filler (t r : Nat) (ht : 10 ≤ t) (hr : r ≤ t) :
    let d := t / 2
    let a := site r
    let b := site (r + t + 1)
    a < d ∧ a + 2 ≤ b ∧ b < t ∧
      (b = d - 1 ∨ (d ≤ b ∧ a ≤ b - d + 1 ∧ b - d ≤ a + 1)) := by
  dsimp [site]
  simp only [if_neg (show ¬ r + t + 1 < 3 by omega),
    if_neg (show ¬ r + t + 1 < 6 by omega)]
  split
  · omega
  · split <;> omega

/-- The seam pins remove every long pair in a window of length three. -/
theorem window (d i j : Nat) (hij : i ≤ j) (hlen : j ≤ i + 2)
    (hi : i ≠ d - 1) (hj : j ≠ d) :
    col d i ≤ col d j + 2 ∧ col d j ≤ col d i + 2 := by
  unfold col
  split <;> split <;> omega

#print axioms filler
#print axioms window

end FoldedGuardPools
