import PhysicalPnp.ClauseSyndromeIndependentWork

/-! An indexed-operation allowance for the independent-column branch.
Coordinate names and list links have unit read cost. Finite signals have
at most r names each. Equality, copying and symmetric difference can use
quadratic scans of those names. The final flow stage uses its own metered
table-copy, arc-scan, and path-lookup count. -/
namespace PhysicalPnp.ClauseSyndrome.Independent.Indexed

/-- A list of m cells supplies 2m columns. Filtering and deduplicating needs
at most a quadratic array of comparisons. Labeling each input column scans
this dictionary for membership and first position. Boolean word-to-set
conversion makes at most 2m list-index lookups, each of length at most 2m.
These allowances cover the bookkeeping even on an early return. -/
def dictionary (r m : ℕ) := 64*(r+1)^2*(2*m+1)^2

/-- Each call scans at most k pivots, including zero pivots. Each update
chooses a representative, scans or copies a signal and advances a list
entry. Charge comparisons and set operations on bounded-size signals. -/
def elimination (r k calls updates : ℕ) := 64*(r+1)^2*((k+1)*(calls+1)+updates)

def budget (r m : ℕ) :=
  dictionary r m+elimination r (2*m) (4*m) (2*(2*m)^3)+Axis.Work.budget (2*m) m

def measure (cs : List (Cell r)) (t : Signal r) : Axis.Work.Run (Option (List Choice)) :=
  let xs:=basis cs
  let prepared:=prepareWith xs t
  let cost:=dictionary r cs.length+elimination r xs.length prepared.tests prepared.updates
  match prepared.value with
  | none=>⟨none,cost⟩
  | some u=>
    let answer:=Axis.Work.measure (axisCellsWith xs cs) u
    ⟨answer.value,cost+answer.work⟩

theorem value (cs : List (Cell r)) (t : Signal r) : (measure cs t).value=solve cs t := by
  have h := preparation_value cs t
  change (prepareWith (basis cs) t).value=_ at h
  change (prepareWith (basis cs) t).value=
    (if check (basis cs) then targetFor (basis cs) t else none) at h
  cases yes : check (basis cs) <;> cases seen : targetFor (basis cs) t <;>
    simp [measure,h,solve,solveWith,yes,seen,Axis.Work.value]

private theorem flow_mono {r d : ℕ} (m : ℕ) (h : r≤d) : Axis.Work.budget r m≤Axis.Work.budget d m := by
  unfold Axis.Work.budget Axis.Work.fitBudget Axis.Work.setup Axis.Work.roundCost
    SignedCutFlow.flowBound Axis.Flow.vertices Axis.Flow.edges
  gcongr

theorem bound (cs : List (Cell r)) (t : Signal r) : (measure cs t).work≤budget r cs.length := by
  have size:=basis_length cs
  obtain ⟨tests,updates⟩:=preparation_budget cs t
  change (prepareWith (basis cs) t).tests≤_ at tests
  change (prepareWith (basis cs) t).updates≤_ at updates
  have prep : elimination r (basis cs).length (prepareWith (basis cs) t).tests
      (prepareWith (basis cs) t).updates ≤ elimination r (2*cs.length) (4*cs.length)
        (2*(2*cs.length)^3) := by
    have tq : (prepareWith (basis cs) t).tests≤4*cs.length := by omega
    have uq := updates.trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left size 3))
    unfold elimination; gcongr
  unfold measure
  dsimp only
  split
  · exact (Nat.add_le_add_left prep _).trans (Nat.le_add_right _ _)
  · rename_i u _
    have flow := Axis.Work.bound (axisCellsWith (basis cs) cs) u
    have len : (axisCellsWith (basis cs) cs).length=cs.length := by simp [axisCellsWith]
    rw [len] at flow
    exact Nat.add_le_add (Nat.add_le_add_left prep _) (flow.trans (flow_mono _ size))

end PhysicalPnp.ClauseSyndrome.Independent.Indexed
