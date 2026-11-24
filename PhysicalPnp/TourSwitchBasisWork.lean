import PhysicalPnp.TourSwitchBasis

/-! Indexed-operation bounds for the materialized binary-field search. The
inputs are a seed, an output row and two stored dense matrices per layer.
The allowance counts indexed reads and writes, binary field operations,
indices and list operations, including residual construction, traversal
and the returned history. Construction of the input matrices is external. -/
namespace PhysicalPnp.TourSwitchBasis

theorem history_length (seed : Vec D) (rev : List (Layer D)) (c : Candidate D)
    (mem : c ∈ (stages seed rev).value) : c.history.length = rev.length := by
  have found := (path_iff seed rev c.history c.point).1 (stages_reachable seed rev c mem)
  simpa only [List.length_reverse] using follow_length found

theorem successor_budget (seed : Vec D) (rev : List (Layer D)) (step : Layer D) :
    (successors step (stages seed rev).value).length ≤ 2*D := by
  rw [successors_length]
  exact Nat.mul_le_mul_left _ (stages_length seed rev)

private theorem square_le_cube (D : ℕ) : (D+1)^2 ≤ (D+1)^3 := by
  rw [pow_succ (D+1) 2]
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos D)

theorem stages_work (seed : Vec D) (rev : List (Layer D)) :
    (stages seed rev).work ≤ 120*(D+1)^3*(rev.length+1) := by
  induction rev with
  | nil =>
    have base := compress_work Candidate.point [Candidate.mk seed []]
    change (compressReport _ _).work ≤ _
    refine base.trans ?_
    simp only [List.length_cons, List.length_nil]
    simpa only [Nat.zero_add, Nat.mul_one] using
      (Nat.mul_le_mul (by decide : 22*(0+1+1) ≤ 120) (square_le_cube D))
  | cons step rev ih =>
    let parents := (stages seed rev).value
    have small : parents.length ≤ D := stages_length seed rev
    have count : 2*parents.length+1 ≤ 2*(D+1) := by omega
    have compression := compress_work Candidate.point (successors step parents)
    rw [successors_length] at compression
    have reduced := compression.trans
      (Nat.mul_le_mul_right ((D+1)^2) (Nat.mul_le_mul_left 22 count))
    have expansion := Nat.mul_le_mul_left (32*(D+1)^2) (Nat.add_le_add_right small 1)
    calc
      _ ≤ 120*(D+1)^3*(rev.length+1) + 22*(2*(D+1))*(D+1)^2 + 32*(D+1)^2*(D+1) :=
        Nat.add_le_add (Nat.add_le_add ih reduced) expansion
      _ = 120*(D+1)^3*(rev.length+1) + 76*(D+1)^3 := by ring
      _ ≤ 120*(D+1)^3*(rev.length+1) + 120*(D+1)^3 :=
        Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide : 76 ≤ 120)) _
      _ = _ := by simp only [List.length_cons]; ring

/-- The search uses cubic work per switch in the supplied vector dimension
and returns the entire chronological flag word on success. -/
theorem work (seed : Vec D) (layers : List (Layer D)) (out : Vec D) :
    (report seed layers out).work ≤ 140*(D+1)^3*(layers.length+1) := by
  have base := stages_work seed layers.reverse
  rw [List.length_reverse] at base
  have small := stages_length seed layers.reverse
  have scanner := Nat.mul_le_mul_left (8*D+8) (Nat.add_le_add_right small 1)
  have scanbound : (8*D+8)*(D+1) ≤ 8*(D+1)^3 := by
    calc
      _ = 8*(D+1)^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (square_le_cube D)
  have allow := Nat.le_mul_of_pos_right (8*(D+1)^3) (Nat.succ_pos layers.length)
  have hist : 4*(layers.length+1) ≤ 4*(D+1)^3*(layers.length+1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity))
  change _ + _ + _ ≤ _
  calc
    _ ≤ 120*(D+1)^3*(layers.length+1) + 8*(D+1)^3*(layers.length+1) +
        4*(D+1)^3*(layers.length+1) := Nat.add_le_add (Nat.add_le_add base
          (scanner.trans (scanbound.trans allow))) hist
    _ ≤ _ := by
      calc
        _ = 132*((D+1)^3*(layers.length+1)) := by ring
        _ ≤ 140*((D+1)^3*(layers.length+1)) := Nat.mul_le_mul_right _ (by decide)
        _ = _ := by ring

end PhysicalPnp.TourSwitchBasis
