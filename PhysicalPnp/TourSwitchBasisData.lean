import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.ToLin
import PhysicalPnp.TourSwitchMergeWalk

/-! Dense binary-field vectors and the forward semantics of a switch word.
Each public matrix is stored by output row. The program rejects either kind
of length mismatch between the matrix list and the list of switches. -/
namespace PhysicalPnp.TourSwitchBasis

abbrev K := ZMod 2
abbrev Vec (D : ℕ) := Vector K D
abbrev Space (D : ℕ) := Fin D → K
abbrev Operator (D : ℕ) := Vector (Vec D) D
abbrev Layer (D : ℕ) := Bool → Operator D
abbrev Meter := TourSwitchMerge.Meter

def dot (out v : Vec D) : K := ∑ i : Fin D, out.get i * v.get i

def apply (A : Operator D) (v : Vec D) : Vec D :=
  Vector.ofFn (fun i => dot (A.get i) v)

@[simp] theorem apply_get (A : Operator D) (v : Vec D) (i : Fin D) :
    (apply A v).get i = ∑ j : Fin D, (A.get i).get j * v.get j := by
  simp [apply, dot, Vector.get]

def asMatrix (A : Operator D) : Matrix (Fin D) (Fin D) K := fun i j => (A.get i).get j

theorem apply_eq (A : Operator D) (v : Vec D) :
    (apply A v).get = (asMatrix A).mulVecLin v.get := by
  funext i
  exact apply_get A v i

def observe (out : Vec D) : Space D →ₗ[K] K where
  toFun v := ∑ i, out.get i * v i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

@[simp] theorem observe_get (out v : Vec D) : observe out v.get = dot out v := rfl

def follow (seed : Vec D) : List (Layer D) → List Bool → Option (Vec D)
  | [], [] => some seed
  | A :: rest, flag :: flags => follow (apply (A flag) seed) rest flags
  | _, _ => none

theorem follow_length {seed v : Vec D} {layers : List (Layer D)} {flags : List Bool}
    (found : follow seed layers flags = some v) : flags.length = layers.length := by
  induction layers generalizing flags seed with
  | nil => cases flags <;> simp_all [follow]
  | cons A rest ih =>
    cases flags with
    | nil => simp [follow] at found
    | cons flag fs => exact congrArg Nat.succ (ih found)

theorem zero_or_one (x : K) : x = 0 ∨ x = 1 := (by decide +kernel : ∀ z : K, z = 0 ∨ z = 1) x

end PhysicalPnp.TourSwitchBasis
