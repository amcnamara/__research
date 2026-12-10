import Std

namespace ConnectedMeasuredSATBands

/-- All depths in a retained factor's closed interval receive the same slab index.
    This also covers the first, negative-index slab in an arbitrary residue choice. -/
theorem retained_index (a b x residue period : Int) (pos : 0 < period)
    (left : a ≤ x) (right : x ≤ b) (kept : b < a + (residue-a) % period) :
    (x-residue-1) / period = -((residue-a) / period)-1 := by
  have split := Int.emod_add_ediv (residue-a) period
  have upper := Int.emod_lt_of_pos (residue-a) pos
  let rem := period - (residue-a) % period - 1 + (x-a)
  apply ((Int.ediv_emod_unique (a := x-residue-1) (r := rem) pos).mpr ?_).1
  dsimp [rem]
  constructor
  · rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
    omega
  · omega

/-- Two retained tables meeting the same measured phase share the slab of any of
    its physical occurrences. The phase bit can therefore be assigned just once. -/
theorem shared_phase (a b c d x residue period : Int) (pos : 0 < period)
    (ax : a ≤ x) (xb : x ≤ b) (cx : c ≤ x) (xd : x ≤ d)
    (first : b < a + (residue-a) % period) (second : d < c + (residue-c) % period) :
    (a-residue-1) / period = (c-residue-1) / period := by
  have aa := retained_index a b a residue period pos (by omega) (by omega) first
  have xx := retained_index a b x residue period pos ax xb first
  have cc := retained_index c d c residue period pos (by omega) (by omega) second
  have yy := retained_index c d x residue period pos cx xd second
  omega

/-- With up to one incompatible pair per eight edges the weighted range bound
    fits strictly inside the calibrated old-failure allowance. -/
theorem wall_margin (edges : Nat) (large : 8 ≤ edges) :
    36 * 69 * edges < 5000 * (2 * (edges / 2 - edges / 8)) := by omega

/-- Uniform over the physical root. The nearby column can be reached through at
    most one row of short vertical moves, while the far boundary is forced. -/
theorem row_depth_range (side near far : Int) (large : 200 ≤ side)
    (nearBound : 32 * near ≤ 32 * 94 + 45 * (side - 1))
    (farBound : 15 * (side - 1) - 128 ≤ 2 * far) :
    5 * side ≤ far - near := by omega

/-- Removing a matching in each partial three-by-three box still leaves room
    between the two calibrated signs after charging every span. -/
theorem sparse_wall_margin (edges : Nat) (large : 64 ≤ edges) :
    36 * 69 * edges < 65536 * (2 * (edges / 32)) := by omega

/-- On the opposite signing the computed lower certificate also clears the
    strict cutoff, allowing the full two-unit uncertainty in calibration. -/
theorem sparse_rejection_margin (edges : Nat) (large : 84 ≤ edges) :
    24 * 69 * (edges + edges / 16) <
      65536 * (2 * ((edges / 16 + 1) / 2 - 1)) := by omega

#print axioms retained_index
#print axioms shared_phase
#print axioms wall_margin
#print axioms row_depth_range
#print axioms sparse_wall_margin
#print axioms sparse_rejection_margin
end ConnectedMeasuredSATBands
