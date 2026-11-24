import PhysicalPnp.TourSwitchBasisData

/-! A run of the stored matrix program factors at any aligned split of its
layer and flag lists. The left record is the forward register. The right
record is the final observation pulled back through the suffix matrices. -/
namespace PhysicalPnp.TourSwitchBasis

/-- Transpose multiplication on a stored observation row. -/
def pullRow (A : Operator D) (out : Vec D) : Vec D :=
  Vector.ofFn fun j => ∑ i, out.get i * (A.get i).get j

private theorem pullRow_get (A : Operator D) (out : Vec D) (j : Fin D) :
    (pullRow A out).get j = ∑ i, out.get i * (A.get i).get j := by
  simp [pullRow, Vector.get]

theorem dot_pullRow (A : Operator D) (out v : Vec D) :
    dot out (apply A v) = dot (pullRow A out) v := by
  simp only [dot, apply_get, pullRow_get, Finset.mul_sum, Finset.sum_mul, ←mul_assoc]
  exact Finset.sum_comm

/-- Forward register after the paired layers and flags. -/
def prefixVector (seed : Vec D) : List (Layer D) → List Bool → Vec D
  | A :: layers, b :: bits => prefixVector (apply (A b) seed) layers bits
  | _, _ => seed

/-- Observation row for the paired suffix layers and flags. -/
def suffixRow (out : Vec D) : List (Layer D) → List Bool → Vec D
  | A :: layers, b :: bits => pullRow (A b) (suffixRow out layers bits)
  | _, _ => out

theorem follow_prefix (seed : Vec D) (pre post : List (Layer D)) (xs ys : List Bool)
    (aligned : xs.length = pre.length) :
    follow seed (pre ++ post) (xs ++ ys) = follow (prefixVector seed pre xs) post ys := by
  induction pre generalizing seed xs with
  | nil => obtain rfl : xs = [] := List.length_eq_zero_iff.mp aligned; rfl
  | cons A rest ih =>
    cases xs with
    | nil => simp at aligned
    | cons b bs => exact ih _ _ (Nat.succ.inj aligned)

theorem observe_suffix (seed out : Vec D) (layers : List (Layer D)) (bits : List Bool)
    (aligned : bits.length = layers.length) :
    (follow seed layers bits).map (dot out) = some (dot (suffixRow out layers bits) seed) := by
  induction layers generalizing seed bits with
  | nil => obtain rfl : bits = [] := List.length_eq_zero_iff.mp aligned; rfl
  | cons A rest ih =>
    cases bits with
    | nil => simp at aligned
    | cons b bs =>
      simpa only [follow, suffixRow, dot_pullRow] using ih (apply (A b) seed) bs (Nat.succ.inj aligned)

/-- Each of the D summands has one factor depending on the prefix flags and
one on the suffix flags. Empty parts and a zero-dimensional register are allowed. -/
theorem cut_factor (seed out : Vec D) (pre post : List (Layer D)) (xs ys : List Bool)
    (leftLength : xs.length = pre.length) (rightLength : ys.length = post.length) :
    (follow seed (pre ++ post) (xs ++ ys)).map (dot out) =
      some (∑ i : Fin D, (prefixVector seed pre xs).get i * (suffixRow out post ys).get i) := by
  rw [follow_prefix seed pre post xs ys leftLength, observe_suffix _ out post ys rightLength]
  simp only [dot, mul_comm]

end PhysicalPnp.TourSwitchBasis
