import PhysicalPnp.HamiltonianDecisionControl

/-! Two degree-two graphs with three alternating six-edge components.
Row choices are enumerated independently before testing the component switches. -/
namespace TourSwitchControl

open PhysicalPnp PhysicalPnp.HamiltonianDecisionControl

abbrev Vertex := Fin 9

def rotateTarget : Vertex → Vertex := ![1, 2, 0, 4, 5, 3, 7, 8, 6]
def firstTarget : Vertex → Vertex := ![3, 5, 6, 1, 8, 0, 7, 2, 4]

def reorder : Equiv.Perm Vertex where
  toFun := ![1, 2, 5, 8, 4, 7, 6, 3, 0]
  invFun := ![8, 0, 1, 7, 4, 2, 6, 5, 3]
  left_inv := by decide
  right_inv := by decide

def first (yes : Bool) : Vertex → Vertex :=
  if yes then firstTarget else firstTarget ∘ reorder

def graph (yes : Bool) : Graph 9 := fun i j =>
  decide (j = first yes i ∨ j = rotateTarget (first yes i))

/-- Each row provides exactly its two legal targets. -/
def rowChoices : List Vertex → List (List Vertex)
  | [] => [[]]
  | j :: rest =>
    let tails := rowChoices rest
    (tails.map (j :: ·)) ++ (tails.map (rotateTarget j :: ·))

/-- Nine distinct targets on nine sites make the chosen successors a permutation. -/
def covers (yes : Bool) : List (List Vertex) :=
  (rowChoices (List.ofFn (first yes))).filter fun p => decide p.Nodup

def switched (yes : Bool) (mask : Fin 8) : List Vertex :=
  List.ofFn fun i : Vertex =>
    let j := first yes i
    if mask.val.testBit (j.val / 3) then rotateTarget j else j

/-- On a cover, each orbit contributes its least vertex exactly once. -/
def cycleCount (p : List Vertex) : ℕ :=
  let next := fun i : Vertex => p[i.val]?.getD i
  ((List.finRange 9).filter fun i =>
    (List.range 9).all fun t => decide (i ≤ (next^[t]) i)).length

theorem components : (∀ yes, Function.Bijective (first yes)) ∧
    (∀ i j : Vertex, (∃ t : Fin 3, (rotateTarget^[t.val]) i = j) ↔ i.val / 3 = j.val / 3) := by
  decide +kernel

theorem every_cover : ∀ yes, (covers yes).Perm (List.ofFn (switched yes)) := by
  decide +kernel

theorem eight_covers : ∀ yes, (covers yes).length = 8 ∧ (covers yes).Nodup := by decide +kernel

theorem profiles :
    (List.ofFn fun mask => cycleCount (switched true mask)) = [3, 3, 3, 1, 3, 3, 3, 1] ∧
    (List.ofFn fun mask => cycleCount (switched false mask)) = [3, 3, 3, 3, 3, 3, 3, 3] := by
  decide +kernel

theorem degree_control : ∀ yes i, inDegree (graph yes) i = 2 ∧ outDegree (graph yes) i = 2 ∧
    graph yes i i = false := by decide +kernel

theorem connected : ∀ yes i j, reachable (graph yes) 8 i j = true := by decide +kernel

private def byRow (yes : Bool) (mask : Vertex → Bool) (i : Vertex) : Vertex :=
  if mask i then rotateTarget (first yes i) else first yes i

/-- Every legal choice of one outgoing edge on the no graph misses some ordered pair. -/
private theorem no_orbit : ∀ mask : Vertex → Bool,
    ¬ ∀ i j : Vertex, ∃ t : Fin 9, ((byRow false mask)^[t.val]) i = j := by
  decide +kernel

private def yesTour : Equiv.Perm Vertex where
  toFun := ![4, 3, 6, 2, 8, 1, 7, 0, 5]
  invFun := ![7, 5, 3, 1, 0, 8, 2, 6, 4]
  left_inv := by decide
  right_inv := by decide

theorem tour_verdict (yes : Bool) : 0 < tourCount (graph yes) ↔ yes = true := by
  cases yes
  · simp only [Bool.false_eq_true, iff_false]
    intro existsTour
    obtain ⟨p, edges, single⟩ := (tour_positive_iff _).mp existsTour
    let mask := fun i => decide (p i ≠ first false i)
    have same : (⇑p) = byRow false mask := by
      funext i
      have edge := of_decide_eq_true (edges i)
      by_cases keep : p i = first false i
      · simp [byRow, mask, keep]
      · simpa [byRow, mask, keep] using edge.resolve_left keep
    have reach : ∀ i j : Vertex, ∃ t : Fin 9, (⇑p)^[t.val] i = j :=
      of_decide_eq_true ((oneOrbit_iff p).mpr single)
    exact no_orbit mask (same ▸ reach)
  · exact iff_of_true ((tour_positive_iff _).mpr
      ⟨yesTour, by decide +kernel, (oneOrbit_iff _).mp (by decide +kernel)⟩) rfl

theorem same_curve (R : Type*) [CommSemiring R] :
    MatchingPartition.partition (weights R (graph true)) = MatchingPartition.partition (weights R (graph false)) := by
  funext q
  exact (MatchingPartition.relabel_readings (weights R (graph true)) reorder q).symm

end TourSwitchControl
