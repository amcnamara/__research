import Std.Tactic

/-! Integer consequences of incidence, balance and local field bounds for the weighted guard. -/
namespace NativeMatchingGuardCuts

/-- Pure-left, pure-right and mixed bag counts. A boundary edge to a mixed bag may
be charged to any of eight incident Margulis arcs. Other crossing arcs have
distinct physical guard contacts. The 9/20 is a lower bound on edge expansion. -/
theorem balanced_native_crossings
    (t left right mixed frontier pureEdges crossing : Nat)
    (partition : left + right + mixed = t)
    (leftBalance : t ≤ 3 * (left + mixed))
    (rightBalance : t ≤ 3 * (right + mixed))
    (edgeExpansion : 9 * min left (right + mixed) ≤ 20 * frontier)
    (arcCharge : frontier ≤ 8 * mixed + pureEdges)
    (disjointCharges : mixed + pureEdges ≤ crossing) :
    3 * t ≤ 169 * crossing := by
  by_cases h : left ≤ right + mixed
  · rw [Nat.min_eq_left h] at edgeExpansion
    omega
  · rw [Nat.min_eq_right (by omega)] at edgeExpansion
    omega

theorem retained_induced_pairs (t crossing retained : Nat)
    (balance : 3 * t ≤ 169 * crossing) (removed : crossing ≤ 18 * retained) :
    t ≤ 1014 * retained := by omega

/-- The earlier sum uses two matched center states, the other uses two mismatches.
Row and column fields cancel irrespective of the first row's preferred column. -/
theorem cheaper_cross_sum (a b c d w : Int) (hw : 0 ≤ w) :
    min ((a+c) + (b+d)) ((a+d+w) + (b+c+w)) = a+b+c+d := by omega

/-- The least energy among the four grouped joint states is at least the sum
of the two unary minima. This prices the cross sum relative to twice that energy. -/
theorem cross_excess (a b c d m u v : Int)
    (ground : min a b + min c d ≤ m)
    (r1 : a-b ≤ u) (r2 : b-a ≤ u) (c1 : c-d ≤ v) (c2 : d-c ≤ v) :
    a+b+c+d ≤ 2*m+u+v := by omega

/-- A binary old gate between two weight-W wires attains this local excess. -/
theorem gate_excess_attained (W : Nat) :
    min (2+(2*W+1)) (0+(2*W+1)) - 2 * min 0 (2*W+1) = 2*W+1 := by omega

#print axioms balanced_native_crossings
#print axioms retained_induced_pairs
#print axioms cheaper_cross_sum
#print axioms cross_excess
#print axioms gate_excess_attained

end NativeMatchingGuardCuts
