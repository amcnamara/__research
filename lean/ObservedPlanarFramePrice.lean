import Std

namespace ObservedPlanarFramePrice

/-- Prices are in units of twice the free/free parity coefficient. Switching
    each omitted exceptional site can add at most 3R incident edge copies
    against 2R copies of its unary price on the registered cubic graph. -/
theorem lower_corner (selectedEdges exceptionalEdges missedContacts : Int)
    (contacts : 0 ≤ missedContacts)
    (incidence : 2 * exceptionalEdges ≤ 2 * selectedEdges + 3 * missedContacts) :
    2 * exceptionalEdges ≤ 2 * selectedEdges + 1073741824 * missedContacts := by
  omega

/-- For the maximum, clearing exceptional sites loses at most the same
    incident edge mass and restores every corresponding unary bonus. -/
theorem upper_corner (selectedEdges ordinaryEdges missedContacts totalContacts : Int)
    (contacts : missedContacts ≤ totalContacts)
    (incidence : 2 * selectedEdges ≤ 2 * ordinaryEdges + 3 * (totalContacts - missedContacts)) :
    2 * selectedEdges + 1073741824 * missedContacts ≤
      2 * ordinaryEdges + 1073741824 * totalContacts := by
  omega

/-- A lower-envelope table loses two units at the exceptional pin parity,
    exactly cancelling the positive fixed-pin Fourier correction. -/
theorem pin_average (mean coef : Int) (pinEven : Bool) :
    mean + (if pinEven then coef else -coef) - (if pinEven then 2*coef else 0)
        = mean-coef := by
  cases pinEven <;> simp <;> omega

/-- Slot 0 denotes absence. Slots 1,2,3 are representatives in the first
    bank, and 4,5,6 in the second. At most three ordinary slots are occupied
    across the private triangle after clearing pairs of ordinary true bits. -/
def occupied (first : Bool) (a b : Nat) : Nat :=
  let member := fun i => if first then 0 < i && i ≤ 3 else 3 < i && i ≤ 6
  (if member a then 1 else 0) + (if a != b && member b then 1 else 0)

def firstBit (parity slot : Nat) : Nat := (parity + (if slot == 0 then 0 else 1)) % 2

/-- Each bank has fifteen rows. The possible negation is on the first
    endpoint at position zero, which belongs to the first bank. -/
def frozenStar (p q a b neg : Nat) : Nat :=
  let covered := if (firstBit p a + neg) % 2 == 1 || firstBit q b == 1 then 1 else 0
  15 - max (covered + occupied true a b) (occupied false a b)

def worstTriangle (bits : Nat) : Nat :=
  let p := bits % 2
  let c := bits / 2 % 2
  let d := bits / 4 % 2
  let slots := List.range 7
  slots.foldl (fun best i =>
    slots.foldl (fun outer j =>
      slots.foldl (fun inner k => max inner
        (frozenStar c p j i 1 + frozenStar c d j k 0 + frozenStar d p k i 1))
        outer) best) 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem worst_received_triangles :
    (List.range 8).map worstTriangle = [43, 43, 43, 42, 43, 42, 44, 42] := by decide

#print axioms lower_corner
#print axioms upper_corner
#print axioms pin_average
#print axioms worst_received_triangles
end ObservedPlanarFramePrice
