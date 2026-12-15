import Mathlib.Tactic

namespace PinningTheEndpointsOfAnUnknownParityLink

-- A propagated site of an unknown block counts on both surviving branches,
-- even when the original pin itself was made outside that block.
theorem pinCredit {I : Type} [DecidableEq I] (bad fixed X : Finset I)
    (next : Bool → Finset I) (kept : ∀ b, fixed ⊆ next b)
    (forced : ∀ b, X ⊆ next b) (i : I) (old : i ∉ fixed)
    (path : i ∈ X) (hits : i ∈ bad) :
    ∀ b, (bad \ next b).card + 1 ≤ (bad \ fixed).card := by
  intro b
  apply Finset.card_lt_card
  constructor
  · intro u hu
    obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨h, fun h' => hn (kept b h')⟩
  · intro rev
    have h := rev (Finset.mem_sdiff.mpr ⟨hits,old⟩)
    exact (Finset.mem_sdiff.mp h).2 (forced b path)

-- Use a rank inequality for the hidden sum and the measured component
-- ranks to bound a union of sites. Overlaps between the sites only help.
theorem activeSites {I J : Type} [DecidableEq I] [DecidableEq J]
    (blocks : Finset I) (measured hidden : I → ℕ) (sites : I → Finset J)
    (rank d : ℕ) (lower : rank ≤ ∑ i ∈ blocks, hidden i)
    (mono : ∀ i ∈ blocks, hidden i ≤ measured i)
    (size : ∀ i ∈ blocks, (sites i).card ≤ d+1) :
    ((blocks.filter (fun i => hidden i < measured i)).biUnion sites).card ≤
      (d+1) * ((∑ i ∈ blocks, measured i) - rank) := by
  let G := blocks.filter (fun i => hidden i < measured i)
  have count : rank + G.card ≤ ∑ i ∈ blocks, measured i := by
    have sum : (∑ i ∈ blocks, hidden i) + G.card ≤ ∑ i ∈ blocks, measured i := by
      have form : G.card = ∑ i ∈ blocks, if hidden i < measured i then 1 else 0 := by
        rw [← Finset.sum_filter]
        simp [G]
      rw [form, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have := mono i hi
      split <;> omega
    omega
  have bound : G.card ≤ (∑ i ∈ blocks, measured i) - rank := by omega
  calc
    (G.biUnion sites).card ≤ ∑ i ∈ G, (sites i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ G, (d+1) := Finset.sum_le_sum fun i hi => size i (Finset.mem_filter.mp hi).1
    _ = (d+1) * G.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ bound

#print axioms pinCredit
#print axioms activeSites

end PinningTheEndpointsOfAnUnknownParityLink
