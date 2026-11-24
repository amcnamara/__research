import PhysicalPnp.TourSwitchDet
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! A bordered matrix puts a rank-one perturbation in a single row.
Its determinant is affine over any commutative ring, including at singular
endpoints. Swapping two successors has precisely this outer-product form. -/
namespace PhysicalPnp.TourSwitchDet

open scoped Matrix

section Algebra
variable {I R : Type*} [CommRing R]

def outer (u v : I → R) : Matrix I I R := fun i j => u i * v j

private def border (A : Matrix I I R) (u v : I → R) (t : R) : Matrix (I ⊕ Unit) (I ⊕ Unit) R :=
  Matrix.fromBlocks A (Matrix.replicateCol Unit u) (Matrix.replicateRow Unit (fun j => -t * v j)) 1

variable [Fintype I] [DecidableEq I]

private theorem border_det (A : Matrix I I R) (u v : I → R) (t : R) :
    (border A u v t).det = (A + t • outer u v).det := by
  rw [border, Matrix.det_fromBlocks_one₂₂]
  congr 1
  ext i j
  simp [Matrix.mul_apply, outer]
  ring

/-- The update may start or end at a singular matrix. -/
theorem rankOne_affine (A : Matrix I I R) (u v : I → R) (t : R) :
    (A + t • outer u v).det = (1-t)*A.det + t*(A + outer u v).det := by
  let B := border A u v
  let k : I ⊕ Unit := .inr ()
  have blend : B t = (B 0).updateRow k ((1-t) • (B 0 k) + t • (B 1 k)) := by
    ext i j
    cases i with
    | inl i => cases j <;> simp [B,k,border,Matrix.updateRow_apply]
    | inr last =>
      cases last
      cases j <;> simp [B,k,border,Matrix.updateRow_apply]
  have replace : (B 0).updateRow k (B 1 k) = B 1 := by
    ext i j
    cases i with
    | inl i => cases j <;> simp [B,k,border,Matrix.updateRow_apply]
    | inr last => cases last; simp [k]
  rw [← border_det, show border A u v t = B t from rfl,blend,
    Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.det_updateRow_smul,
    Matrix.updateRow_eq_self,replace]
  simp [B,border_det]
end Algebra

variable {V : Type*} [DecidableEq V]

def sources (r : V) (e : V × V) (i : Other r) : ℚ := delta i.val e.1 - delta i.val e.2

def targets (r : V) (f : V → V) (e : V × V) (j : Other r) : ℚ :=
  delta (f e.1) j.val - delta (f e.2) j.val

/-- A switch exchanges the targets of its two source rows. This formula also
handles a source or a target coinciding with the deleted root. -/
theorem swap_update (r : V) (f : V → V) (e : V × V) :
    minor r (f ∘ Equiv.swap e.1 e.2) = minor r f + outer (sources r e) (targets r f e) := by
  obtain ⟨a,b⟩ := e
  ext i j
  by_cases ab : a=b
  · subst b
    simp [minor,outer,sources,targets]
  by_cases left : i.val=a
  · simp [minor,outer,sources,targets,left,delta,ab]
  by_cases right : i.val=b
  · simp [minor,outer,sources,targets,right,delta,Ne.symm ab]
  simp [minor,outer,sources,targets,Equiv.swap_apply_of_ne_of_ne left right,delta,left,right]

end PhysicalPnp.TourSwitchDet
