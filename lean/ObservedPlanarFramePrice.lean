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

#print axioms lower_corner
#print axioms upper_corner
#print axioms pin_average
end ObservedPlanarFramePrice
