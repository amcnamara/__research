import Std

namespace PrismCalibrationOrderAndEdges

/-- Starting with 3000c sites and 3000w−1 edges, attach a tree blocks
and b opened bicliques. Length and edge total include their bridges.
The two final pairs of bounds control the displacement in the exponent. -/
def fits (c w M m δ a b : Nat) : Prop :=
  0 < a ∧ 0 < b ∧
  m = 3000*c + 125*a + 12*b ∧
  δ*m = 200*(3000*w-1 + 125*a + 36*b) ∧
  (600-δ)*m ≤ 400*125*a + 800*M ∧ 400*125*a ≤ (600-δ)*m + 800*M ∧
  (δ-200)*m ≤ 400*12*b + 800*M ∧ 400*12*b ≤ (δ-200)*m + 800*M

set_option maxHeartbeats 500000 in
/-- The order depends on M and the chosen density, independently
of the request size, edge count and tilt within the budget. -/
theorem same_order {c w M m δ : Nat} (hw : 1 ≤ w) (h3 : w ≤ 3*c)
    (hc : 3000*c ≤ M) (hm : 64000*M ≤ m)
    (schedule : (δ = 400 ∧ ∃ i, m = 1751+3000*i) ∨
      (δ = 417 ∧ ∃ i, m = 369400+600000*i)) :
    ∃ a b, fits c w M m δ a b := by
  rcases schedule with ⟨rfl,i,rfl⟩ | ⟨rfl,i,rfl⟩
  · refine ⟨7+12*i+12*w-36*c, 73+125*i+125*c-125*w, ?_⟩
    unfold fits
    omega
  · refine ⟨1352+2196*i+12*w-36*c, 16700+27125*i+125*c-125*w, ?_⟩
    unfold fits
    omega

#print axioms same_order

end PrismCalibrationOrderAndEdges
