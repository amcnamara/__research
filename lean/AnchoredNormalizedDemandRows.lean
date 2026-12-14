import Std

namespace AnchoredNormalizedDemandRows

/-- A single residual row evaluated at every constant test symbol
determines a multiplier. Field division and linearity are explicit
hypotheses, independent of the choice of local basis. -/
theorem oneRow {F B W : Type} (zero : F) (nil : B)
    (sub mul : F → F → F) (minus : B → B → B)
    (proj : F → B) (response : F → W → B) (probe : F → W)
    (cancel : ∀ a b, sub a b = zero → a = b)
    (dist : ∀ a b c, mul (sub a b) c = sub (mul a c) (mul b c))
    (division : ∀ x, x ≠ zero → ∀ y, ∃ c, mul x c = y)
    (linear : ∀ x y, proj (sub x y) = minus (proj x) (proj y))
    (diag : ∀ x, minus x x = nil)
    (live : ∃ w, proj w ≠ nil)
    (test : ∀ a c, response a (probe c) = proj (mul a c)) :
    ∀ a b, response a = response b → a = b := by
  intro a b h
  apply cancel
  apply Classical.byContradiction
  intro bad
  obtain ⟨y,hy⟩ := live
  obtain ⟨c,hc⟩ := division _ bad y
  have equal : proj (mul a c) = proj (mul b c) := by
    rw [← test,← test,h]
  apply hy
  rw [← hc, dist, linear, equal, diag]

/-- If two lists agree on all blocks named by the observation
transcript, all the returned rows agree. -/
theorem rows {I J A B : Type} (source : I → Option J)
    (emit : I → Option A → B) (left right : J → A)
    (seen : List I)
    (agree : ∀ i ∈ seen, ∀ j, source i = some j → left j = right j) :
    seen.map (fun i => emit i ((source i).map left)) =
    seen.map (fun i => emit i ((source i).map right)) := by
  apply List.map_congr_left
  intro i hi
  cases h : source i with
  | none => rfl
  | some j => simp [agree i hi j h]

/-- After the public anchors there are enough unrestricted active
blocks for all three union estimates. -/
theorem available (d k t : Nat) (large : 66 ≤ d) (small : 100*k < 256*d)
    (round : 1000*t < 466*(256*d) + 1000) :
    t+(d+k+2)+2*k ≤ 256*d ∧
    t+1+k ≤ 128*d ∧ t+(k+1)+k ≤ 127*d := by
  omega

/-- Count the explicit constraints and the complementary message
dimension without taking differences in the natural numbers. -/
theorem exactRank (source privateBlocks upper lower localDim degree k part top
    variables old lowRest rem blocks : Nat)
    (shape : blocks = source + (k+1) + 1 + privateBlocks)
    (split : upper = part+top) (positive : upper = rem+1)
    (base : source = variables+old) (low : blocks = degree+lowRest) :
    (old+top+(source+1)*rem+privateBlocks*upper+lowRest*lower) +
    (variables+1+blocks*localDim+degree*lower+k*upper+part) =
    blocks*(localDim+lower+upper) := by
  have high : (source+1)*rem+privateBlocks*upper+k*upper+top+part+source+1 =
      blocks*upper := by
    simp only [shape, Nat.add_mul, Nat.one_mul]
    have a : source*upper = source*rem + source := by
      rw [positive,Nat.mul_add,Nat.mul_one]
    omega
  have lowCount : degree*lower+lowRest*lower = blocks*lower := by
    rw [← Nat.add_mul, low]
  rw [Nat.mul_add, Nat.mul_add]
  omega

#print axioms oneRow
#print axioms rows
#print axioms available
#print axioms exactRank

end AnchoredNormalizedDemandRows
