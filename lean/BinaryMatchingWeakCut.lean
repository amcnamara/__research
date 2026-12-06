import Std.Tactic

/-! One fair flip per recovered level and separate coins at the two ends that
have no satisfied incident block. A source edge joins distinct vertices. -/
namespace BinaryMatchingWeakCut

/-- Labels 0–5 encode two roles and three levels. Label 6 is unanchored. -/
abbrev Label := Fin 7

def outputBit (label : Label) (fresh sample : Nat) : Bool :=
  if label.val = 6 then sample.testBit fresh
  else (decide (label.val >= 3)) != sample.testBit (label.val % 3)

def monochromaticCount (a b : Label) : Nat :=
  ((List.range 32).filter fun sample => outputBit a 3 sample == outputBit b 4 sample).length

def weakFloor (a b : Label) : Nat :=
  if a.val = 6 || b.val = 6 then 1
  else if a.val / 3 == b.val / 3 then (if a.val % 3 == b.val % 3 then 2 else 1)
  else (if a.val % 3 == b.val % 3 then 0 else 2)

theorem fair_edge_bound : ∀ a b : Label,
    monochromaticCount a b ≤ 16 * weakFloor a b := by decide

/-- At this coin the two losses count the newly determined edges for the
two assignments. Contributions of other edges remain in the common term. -/
theorem fixing_one_coin (common whenFalse whenTrue : Nat) :
    2 * (common + min whenFalse whenTrue) ≤ 2 * common + whenFalse + whenTrue := by omega

#print axioms fair_edge_bound
#print axioms fixing_one_coin
end BinaryMatchingWeakCut
