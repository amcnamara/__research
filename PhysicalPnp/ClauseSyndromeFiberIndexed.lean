import PhysicalPnp.ClauseSyndromeFiberReader
import PhysicalPnp.ClauseSyndromeFiberMeter
import PhysicalPnp.ClauseSyndromeIndependentIndexed

/-! Combine dictionary construction, measured elimination and label copying,
and the public unit-flow work into one indexed bound for arbitrary boards. -/
namespace PhysicalPnp.ClauseSyndrome.Fiber.Indexed

open Independent (basis axisCells axisCellsWith)
open Independent.Indexed (dictionary elimination)

/-- A copied row lifts at most k coordinate names. A finite set operation,
including insertion and copying, fits within a quadratic scan. Each branch
also has a constant number of list operations and a binary target update,
charged by the elimination allowance. -/
def rows (k lifts queries : ℕ) := 16*(k+1)^2*(lifts+queries+1)

def maxQueries (k d : ℕ) := 2+2*k*2^d

def budget (r m k d : ℕ) :=
  let queries := maxQueries k d
  dictionary r m + elimination r k queries (k^2*queries) +
    rows k (k*2^d) queries + 2^d * Axis.Work.budget k m

def measure (cs : List (Cell r)) (t : Signal r) : Axis.Work.Run (Option (List Choice)) :=
  let xs := basis cs
  let prep := metered xs t
  let tested := place (axisCellsWith xs cs) prep.words
  ⟨tested.found.map Prod.snd,
    dictionary r cs.length + elimination r xs.length prep.checks prep.updates +
      rows xs.length prep.copies prep.checks + tested.indexedWork⟩

theorem value (cs : List (Cell r)) (t : Signal r) : (measure cs t).value=solve cs t := by
  simp only [measure,solve,decode,axisCells,(metered_value _ _).1]

theorem bound (cs : List (Cell r)) (t : Signal r) :
    (measure cs t).work≤budget r cs.length (basis cs).length (excess (basis cs)) := by
  let xs := basis cs
  let prep := metered xs t
  let q := maxQueries xs.length (excess xs)
  have observed := metered_value xs t
  have meters := metered_work xs t
  have queries : prep.checks ≤ q := observed.2 ▸ work xs t
  have size : prep.words.length ≤ 2^(excess xs) := by
    dsimp only [prep]
    rw [observed.1,count]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have flips : prep.updates ≤ xs.length^2*q := meters.1.trans (Nat.mul_le_mul_left _ queries)
  have lifts : prep.copies ≤ xs.length*2^(excess xs) := meters.2.trans (Nat.mul_le_mul_left _ size)
  have setup : elimination r xs.length prep.checks prep.updates ≤ elimination r xs.length q (xs.length^2*q) := by
    unfold elimination
    gcongr
  have moving : rows xs.length prep.copies prep.checks ≤ rows xs.length (xs.length*2^(excess xs)) q := by
    unfold rows
    gcongr
  have flow := indexed_matching_work cs t
  change (place (axisCellsWith xs cs) (scan xs t).value).indexedWork≤_ at flow
  rw [←observed.1] at flow
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left setup _) moving) flow

end PhysicalPnp.ClauseSyndrome.Fiber.Indexed
