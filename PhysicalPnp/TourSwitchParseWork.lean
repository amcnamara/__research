import PhysicalPnp.TourSwitchParseBounds

/-! Indexed work for producing the board and its two factor lists. One unit
allows an index addition, multiplication or comparison, a Boolean operation,
a list cell, a vector lookup/write, or a pair-field access. Input conversion,
both matrix scans, validation, allocation, orbit walks and output construction
receive worst-case allowances. The binary matching solver supplies its actual
meter. Counter arithmetic and the downstream tour search are excluded. -/
namespace PhysicalPnp.TourSwitchParse

open GroundReadoutBinarySolver (Meter)

structure Schedule (n : ℕ) where
  board : Board n
  large : List (Perm n)
  small : List (Fin n × Fin n)

def schedule (B : Board n) : Schedule n :=
  let d := B.directory
  ⟨B,d.large,d.small⟩

/-- Total port-list cells charged when checking all row and column lengths.
Short-circuit validation only reduces the number of cells inspected. -/
def validationCells (C : Census n) : ℕ := ∑i : Fin n, (C.row[i.val].length+C.col[i.val].length)

theorem validationCells_le (A : Matrix n) : validationCells (census A)≤2*n^2 := by
  have atMost (p : Fin n→Bool) : (neighbors p).length≤n := by
    simpa [neighbors] using (List.length_filter_le p (List.finRange n))
  unfold validationCells
  calc
    _ ≤ ∑ _ : Fin n, (n+n) := Finset.sum_le_sum (fun i _=>by
      simpa [census] using Nat.add_le_add (atMost (A i)) (atMost fun k=>A k i))
    _ = _ := by simp; ring

/-- The two incidence scans test exactly two complete squares of candidates. -/
theorem matrix_tests (n : ℕ) :
    (∑ _ : Fin n,(List.finRange n).length)+(∑ _ : Fin n,(List.finRange n).length)=2*n^2 := by
  simp; ring

/-- At each site the least representative uses n successive positions, followed
by one minimum scan of that list. Both passes are charged below. -/
theorem orbit_visits (B : Board n) : (∑i : Fin n,(B.walk i).length)=n^2 := by simp [Board.walk,pow_two]

/-- Per matrix cell and direction, charge 14 operations for index production,
bounds testing, fetching a bit, filtering and constructing list cells. The linear
allowance covers diagonal tests, constant-size port extraction, and writing
one exclusion per column. -/
def graphAllowance (C : Census n) := 28*n^2 + 3*validationCells C + 64*n + 24

/-- Each original source switch is an opposite-row choice followed by the
two-port inverse lookup in `Ports.back`. Sixty indexed operations per walk
position cover these lookups, the list cells and minimum. The linear allowance
covers class caching, both root scans, two-step short tests and output lists.
Each extracted long factor closes over the common cached class vector. -/
def orbitAllowance (n : ℕ) := 60*n^2 + 120*n + 32

def inspected (A : Matrix n) : Meter (Option (Schedule n)) :=
  let C := census A
  let front := graphAllowance C
  if good : validate A C=true then
    let P := C.ports
    let sol := GroundReadoutBinarySolver.metered P.clauses
    let work := front+sol.steps
    match found : sol.value with
    | none => ⟨none,work⟩
    | some v =>
      let h := incidence A ((validate_iff A).mp good)
      let ok := GroundReadoutBinarySolver.sound _ _ ((GroundReadoutBinarySolver.metered_solve _).symm.trans found)
      let B := board h (GroundReadoutBinarySolver.read v) ((clauses_iff h _).mp ok)
      ⟨some (schedule B),work+orbitAllowance n⟩
  else ⟨none,front⟩

theorem inspected_value (A : Matrix n) : (inspected A).value=(analyze A).map schedule := by
  unfold inspected analyze
  dsimp only
  split
  next good =>
    split
    next noneFound =>
      split
      next => rfl
      next v hv => simp [GroundReadoutBinarySolver.metered_solve,hv] at noneFound
    next v found =>
      split
      next hv => simp [GroundReadoutBinarySolver.metered_solve,hv] at found
      next w hw =>
        have eq : v=w := Option.some.inj ((found.symm.trans (GroundReadoutBinarySolver.metered_solve _)).trans hw)
        subst w
        rfl
  next => rfl

theorem inspected_steps (A : Matrix n) : (inspected A).steps ≤ 500*(n+1)^3 := by
  have cells := validationCells_le A
  have budget := solver_work (census A).ports
  unfold GroundReadoutBinarySolver.work at budget
  have full : graphAllowance (census A) +
      (GroundReadoutBinarySolver.metered (census A).ports.clauses).steps + orbitAllowance n ≤
      500*(n+1)^3 := by
    unfold graphAllowance orbitAllowance
    nlinarith [Nat.zero_le (n^3)]
  unfold inspected
  dsimp only
  split
  · split
    · exact (Nat.le_add_right _ _).trans full
    · exact full
  · exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans full)

/-- Turn the raw list into a single indexed store before testing its shape. -/
def prepare (n : ℕ) (bits : List Bool) : Meter (Option (Schedule n)) :=
  let data := bits.toArray
  let load := 4*data.size+6
  if data.size=n*n then
    let result := inspected (bytes n data)
    ⟨result.value,load+result.steps⟩
  else ⟨none,load⟩

theorem prepare_value (n : ℕ) (bits : List Bool) : (prepare n bits).value=(parse n bits).map schedule := by
  by_cases h : bits.length=n*n <;> simp [prepare,parse,h,inspected_value]

theorem prepare_steps (n : ℕ) (bits : List Bool) :
    (prepare n bits).steps ≤ 4*bits.length+6+500*(n+1)^3 := by
  by_cases h : bits.length=n*n <;> simp [prepare,h,inspected_steps]

/-- Even with an independently supplied, invalid dimension, rejection costs
just the raw conversion and shape check. -/
theorem wrong_shape_steps (n : ℕ) (bits : List Bool) (bad : bits.length≠n*n) :
    (prepare n bits).steps=4*bits.length+6 := by simp [prepare,bad]

end PhysicalPnp.TourSwitchParse
