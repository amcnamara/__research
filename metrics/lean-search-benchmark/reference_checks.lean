import MatchingHalfCliqueDual
import UnmatchedRowsAndColumns
import PaddedMatchingGuardDecision

/-! Applications and counterexamples for the six retrospective search controls. -/
namespace SearchBenchmarkControls

open MatchingHalfCliqueDual

example (gates : List Gate) (wire out : Nat) (v : Nat → Bool) :
    run wire (fun i => !(v i)) (gates.map Gate.dual) out = !(run wire v gates out) :=
  circuit_dual gates wire v out

example (gs : List Gate) : (gs.map Gate.dual).length = gs.length ∧
    ((gs.map Gate.dual).map Gate.inversions).sum = (gs.map Gate.inversions).sum := cost_dual gs

open UnmatchedRowsAndColumns

example (old fresh : Graph) (F H : List Edge) (a : Maximum old F) (b : Maximum fresh H)
    (apart : ∀ e ∈ F, ∀ t, fresh t = true → Apart e t) :
    Maximum (fun t => old t || fresh t) (F ++ H) := add_on_unmatched old fresh F H a b apart

private def singleEdgeGraph (p : Edge) : Graph := fun e => decide (e = p)

private theorem singleton_max (p : Edge) : Maximum (singleEdgeGraph p) [p] := by
  constructor
  · constructor
    · simp
    · intro e he
      have eq : e = p := List.mem_singleton.mp he
      simp [singleEdgeGraph, eq]
  · intro other h
    cases other with
    | nil => simp
    | cons e rest =>
      cases rest with
      | nil => simp
      | cons f tail =>
        have he : e = p := by simpa [singleEdgeGraph] using h.2 e (by simp)
        have hf : f = p := by simpa [singleEdgeGraph] using h.2 f (by simp)
        have apart := (List.pairwise_cons.mp h.1).1 f (by simp)
        exact (apart.1 (by rw [he, hf])).elim

example : Maximum (singleEdgeGraph (0,0)) [(0,0)] ∧ Maximum (singleEdgeGraph (1,0)) [(1,0)] :=
  ⟨singleton_max _, singleton_max _⟩

example : ¬ Matching (fun e => decide (e = (0,0) ∨ e = (1,0))) [(0,0),(1,0)] := by
  intro h
  have a := (List.pairwise_cons.mp h.1).1 (1,0) (by simp)
  exact a.2 rfl

example {α : Type} (bucket : α → Prop) (w : α) (iso : ∀ x, bucket x ↔ x = w) (bit : α → Bool) :
    (∃ x, bucket x ∧ bit x = true) ↔ bit w = true := PaddedMatchingGuardDecision.unique_one_bit bucket w iso bit

example : ¬ (∀ w y : Bool, (fun _ : Bool => True) w → (fun _ : Bool => True) y → y = w) := by
  intro h
  cases h false true trivial trivial

end SearchBenchmarkControls
