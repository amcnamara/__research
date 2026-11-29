import Std.Tactic

namespace WithheldColdStarPrediction

def spin (values : List Bool) : Int :=
  (values.map (fun b => if b then (1 : Int) else -1)).sum

theorem sumFloor (values : List Bool) : -(values.length : Int) ≤ spin values := by
  induction values with
  | nil => decide
  | cons a xs ih =>
    cases a <;> simp [spin] at * <;> omega

theorem joinSpin (xs ys : List Bool) : spin (xs ++ ys) = spin xs + spin ys := by
  induction xs with
  | nil => simp [spin]
  | cons a xs ih =>
    cases a <;> simp [spin] at * <;> omega

/-- Removing a history from a population can increase the unnormalized
signed score of the remaining query rows by at most the history length. -/
theorem withheldUpper (seen future : List Bool)
    (no : 1000 * spin (seen ++ future) ≤ 7 * ((seen ++ future).length : Int)) :
    1000 * spin future ≤ 7 * ((seen ++ future).length : Int) + 1000 * (seen.length : Int) := by
  have floorBound := sumFloor seen
  rw [joinSpin] at no
  omega

def oldMass (xs : List (Bool × Nat)) := (xs.map Prod.snd).sum
def missedMass (xs : List (Bool × Nat)) := (xs.map (fun x => if x.1 then x.2 else 0)).sum
def nextMass (xs : List (Bool × Nat)) := (xs.map (fun x => if x.1 then x.2 else 256*x.2)).sum

/-- The new row multiplies a matched weight by 256 and a missed
weight by one in the common-integer normalization. -/
theorem coldFactor (xs : List (Bool × Nat)) :
    nextMass xs + 255*missedMass xs = 256*oldMass xs := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rcases x with ⟨flag, mass⟩
    cases flag <;> simp [oldMass,missedMass,nextMass] at * <;> omega

#print axioms withheldUpper
#print axioms coldFactor

end WithheldColdStarPrediction
