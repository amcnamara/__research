import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
A fixed complement minor. A uses the selected signs. Hidden columns in U
are replaced by unsigned sums. D marks choices of opposite signs.
-/

namespace UnsignedInvisibleColumns
open Finset Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
variable (A B : Matrix I I (ZMod 2))

def choose (U D : Finset I) : Matrix I I (ZMod 2) :=
  Matrix.of fun i j =>
    if j ∈ U then A i j + B i j else if j ∈ D then B i j else A i j

theorem split (U D : Finset I) (j : I) (hu : j ∉ U) (hd : j ∉ D) :
    (choose A B (insert j U) D).det =
    (choose A B U D).det + (choose A B U (insert j D)).det := by
  let M := choose A B U D
  let a : I → ZMod 2 := fun i => A i j
  let b : I → ZMod 2 := fun i => B i j
  have e (x) (i l : I) :
      M.updateCol j x i l = if l = j then x i else M i l := by
    by_cases h : l = j <;> simp [h, Matrix.updateCol_apply, Ne.symm]
  have ha : M.updateCol j a = M := by
    ext i l
    rw [e]
    by_cases h : l = j <;> simp [h, a, M, choose, hu, hd]
  have hb : M.updateCol j b = choose A B U (insert j D) := by
    ext i l
    rw [e]
    by_cases h : l = j <;> simp [h, b, M, choose, hu]
  have hab : M.updateCol j (a + b) = choose A B (insert j U) D := by
    ext i l
    rw [e]
    by_cases h : l = j <;> simp [h, a, b, M, choose]
  rw [← hab, Matrix.det_updateCol_add, ha, hb]

theorem unsigned (U D : Finset I) (disj : ∀ j ∈ U, j ∉ D)
    (other : ∀ S : Finset I, S ⊆ U → S.Nonempty →
      (choose A B ∅ (S ∪ D)).det = 0) :
    (choose A B U D).det = (choose A B ∅ D).det := by
  induction U using Finset.induction_on generalizing D with
  | empty => rfl
  | @insert j U hj ih =>
    have hD := disj j (by simp)
    have h (i) (hi : i ∈ U) := disj i (by simp [hi])
    rw [split A B U D j hj hD, ih D h
        (fun S hs => other S (hs.trans (subset_insert j U)))]
    have h' (i) (hi : i ∈ U) : i ∉ insert j D := by
      have ne : i ≠ j := by intro e; exact hj (e ▸ hi)
      simp [ne, h i hi]
    have hy (S : Finset I) (hs : S ⊆ U) (_ : S.Nonempty) :
        (choose A B ∅ (S ∪ insert j D)).det = 0 := by
      have t := other (insert j S) (insert_subset_insert j hs) (by simp)
      simpa using t
    rw [ih _ h' hy]
    have bad := other {j} (by simp) (by simp)
    simpa using congrArg (fun x => (choose A B ∅ D).det + x) bad

#print axioms unsigned
end UnsignedInvisibleColumns
