import PhysicalPnp.GridWitnessOrderFiles
import PhysicalPnp.TourSwitchBasisCut

/-! An ordered matrix reader gets one bit per grid site. The target is the
ordinary native mask verifier on the serialized grid and the mask induced by
that assignment. Even a separately chosen public program for every grid
size and variable order needs exponentially many coordinates in the grid's side length. -/
namespace PhysicalPnp.GridWitnessOrder

open TourSwitchBasis (K Layer Vec dot follow prefixVector suffixRow)

def orderedBits (order : Fin (k*k) ≃ Site k) (a : Site k → Bool) : List Bool :=
  List.ofFn fun j => a (order j)

theorem orderedBits_length (order : Fin (k*k) ≃ Site k) (a : Site k → Bool) :
    (orderedBits order a).length = k*k := List.length_ofFn

private theorem index_mem (order : Fin (k*k) ≃ Site k) (i : Fin (k*k)) :
    order i ∈ midpoint order ↔ i.val < k*k/2 := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
    have same : j.val = i.val := congrArg Fin.val (order.injective hj)
    exact same ▸ j.isLt
  · intro h
    exact Finset.mem_map.mpr ⟨⟨i.val, h⟩, Finset.mem_univ _, rfl⟩

private def leftBits (order : Fin (k*k) ≃ Site k) (x : Left (midpoint order)) :=
  (orderedBits order (join _ x (fun _ => false))).take (k*k/2)

private def rightBits (order : Fin (k*k) ≃ Site k) (y : Right (midpoint order)) :=
  (orderedBits order (join _ (fun _ => false) y)).drop (k*k/2)

private theorem ordered_join (order : Fin (k*k) ≃ Site k) (x : Left (midpoint order))
    (y : Right (midpoint order)) :
    orderedBits order (join _ x y) = leftBits order x ++ rightBits order y := by
  let bits := orderedBits order (join _ x y)
  have leftEq : bits.take (k*k/2) = leftBits order x := by
    apply List.ext_getElem
    · simp [bits, leftBits, orderedBits]
    · intro i hi _
      have lt : i < k*k/2 := lt_of_lt_of_le hi (List.length_take_le ..)
      simp [bits, leftBits, orderedBits, join, index_mem, lt]
  have rightEq : bits.drop (k*k/2) = rightBits order y := by
    apply List.ext_getElem
    · simp [bits, rightBits, orderedBits]
    · intro i _ _
      simp [bits, rightBits, orderedBits, join, index_mem]
  rw [←leftEq, ←rightEq, List.take_append_drop]

/-- Exactness is a condition on every source assignment, tested through the
original file and its literal-occurrence mask. The public layers may depend
on the file and the order. -/
def ExactLayers (order : Fin (k*k) ≃ Site k) (seed out : Vec D) (layers : List (Layer D)) : Prop :=
  ∀ a : Site k → Bool,
    (follow seed layers (orderedBits order a)).map (dot out) = some 1 ↔
      BinarySATVerifier.accepts (file k) (nativeMask a) = true

theorem wrong_length_rejects (order : Fin (k*k) ≃ Site k) (seed : Vec D)
    (layers : List (Layer D)) (wrong : layers.length ≠ k*k) (a : Site k → Bool) :
    follow seed layers (orderedBits order a) = none := by
  cases h : follow seed layers (orderedBits order a) with
  | none => rfl
  | some v => exact False.elim (wrong ((TourSwitchBasis.follow_length h).symm.trans (orderedBits_length ..)))

/-- Exactness on the all-false witness already forces the correct layer count. -/
theorem exact_layers_length (order : Fin (k*k) ≃ Site k) (seed out : Vec D)
    (layers : List (Layer D)) (correct : ExactLayers order seed out layers) :
    layers.length = k*k := by
  obtain ⟨_, run, _⟩ := Option.map_eq_some_iff.mp ((correct _).mpr (native_witness k))
  exact (TourSwitchBasis.follow_length run).symm.trans (orderedBits_length ..)

/-- Every exact executable ordered binary-field program for the actual grid
verifier has at least this many linear coordinates. -/
theorem executable_dimension (order : Fin (k*k) ≃ Site k) (seed out : Vec D)
    (layers : List (Layer D)) (correct : ExactLayers order seed out layers) : 2^(k/4) ≤ D := by
  have length := exact_layers_length order seed out layers correct
  let pre := layers.take (k*k/2)
  let post := layers.drop (k*k/2)
  let a (x : Left (midpoint order)) (i : Fin D) := (prefixVector seed pre (leftBits order x)).get i
  let b (i : Fin D) (y : Right (midpoint order)) := (suffixRow out post (rightBits order y)).get i
  have factors (x : Left (midpoint order)) (y : Right (midpoint order)) :
      cutMatrix (midpoint order) x y = ∑ i, a x i * b i y := by
    have combined := TourSwitchBasis.cut_factor seed out pre post (leftBits order x) (rightBits order y)
      (by simp [leftBits, pre, orderedBits_length, length]) (by simp [rightBits, post, orderedBits_length, length])
    have restored : pre ++ post = layers := List.take_append_drop ..
    rw [restored, ←ordered_join] at combined
    have hit := (correct (join _ x y)).trans (native_iff _)
    rw [combined, Option.some.injEq] at hit
    change (if Independent (join _ x y) then (1 : K) else 0) = _
    split
    · exact (hit.mpr ‹_›).symm
    · exact ((TourSwitchBasis.zero_or_one _).resolve_right (fun h => ‹¬ _› (hit.mp h))).symm
  simpa using factor_width order a b factors

end PhysicalPnp.GridWitnessOrder
