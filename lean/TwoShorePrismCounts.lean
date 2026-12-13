import MeasuredPlanarOrnamentCodes

open MeasuredPlanarOrnamentCodes

namespace TwoShorePrismCounts

/-- Active slots 2–6 followed by the same slots in the other half. -/
def slots (a b w : Nat) : List Nat :=
  ([2,3,4,5,6].map fun i => bit w (a+i)) ++
  ([2,3,4,5,6].map fun i => bit w (b+i))

def table (left : Bool) : List (List Nat) :=
  if left then (mixedGrounds 2).map (slots 0 5)
  else (mixedGrounds 1).map (slots 5 0)

theorem ten_slots (left : Bool) : table left =
    [[0,1,1,0,0, 0,1,1,0,0],
     [1,0,0,1,0, 0,1,1,0,0],
     [1,0,0,0,1, 0,1,1,0,0]] := by
  have h₁ := congrArg Prod.fst original_mixed_ground_words
  have h₂ := congrArg Prod.snd original_mixed_ground_words
  change mixedGrounds 1 = _ at h₁
  change mixedGrounds 2 = _ at h₂
  cases left
  · change (mixedGrounds 1).map (slots 5 0) = _
    rw [h₁]
    decide
  · change (mixedGrounds 2).map (slots 0 5) = _
    rw [h₂]
    decide

/-- Tying the two C slots allows two binary sources. Tying active B and C
leaves the unique reverse service. -/
theorem source_and_reverse (left : Bool) :
    ((table left).filter fun w => w[4]? == w[9]?) =
       [[0,1,1,0,0, 0,1,1,0,0], [1,0,0,1,0, 0,1,1,0,0]] ∧
    ((table left).filter fun w => w[3]? == w[4]?) =
       [[0,1,1,0,0, 0,1,1,0,0]] := by
  rw [ten_slots]
  decide

def costs (rows : List (List Nat)) (implies : Bool) : List Nat :=
  [(0,0),(0,1),(1,0),(1,1)].map fun (x,y) =>
    (rows.filter fun w =>
      w[3]? == some x && (if implies then w[1]? == some (1-y) else w[4]? == some y)).length

/-- Unique local extension for each allowed pair, in 00,01,10,11 order. -/
theorem both_services (left : Bool) :
    costs (table left) false = [1,1,1,0] ∧
    costs (table left) true = [1,1,0,1] := by
  rw [ten_slots]
  decide

#print axioms ten_slots
#print axioms source_and_reverse
#print axioms both_services
end TwoShorePrismCounts
