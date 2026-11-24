import PhysicalPnp.ClausePinMatchgateSwitch
import Mathlib.Data.Matrix.Kronecker

/-! Independent one-bit basis changes act on each side of a two-versus-two
cut by an invertible Kronecker product. Either convention for transporting
the public switch or the candidate matchgate preserves the rank obstruction. -/
namespace PhysicalPnp.ClausePinMatchgate

open scoped Kronecker
abbrev BitMatrix (K : Type*) := Matrix Bool Bool K
variable {K : Type*} [Field K]

/-- Apply the same four matrices to all sixteen entries, with ordinary
tensor contraction and no postselection on individual assignments. -/
def change (A B C D : BitMatrix K) (f : Tensor K) : Tensor K :=
  fun a b c d=>∑ i : Bool,∑ j : Bool,∑ k : Bool,∑ l : Bool,
    A a i * B b j * C c k * D d l * f i j k l

theorem flat_change (A B C D : BitMatrix K) (f : Tensor K) :
    flat (change A B C D f)=(A ⊗ₖ B) * flat f * (C ⊗ₖ D).transpose := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [flat,change,Matrix.mul_apply,Matrix.transpose_apply,Matrix.kroneckerMap_apply,
    Matrix.kronecker,Fintype.sum_prod_type,Fintype.sum_bool]
  ring

theorem rotate_change (A B C D : BitMatrix K) (f : Tensor K) :
    rotate (change A B C D f)=change D A B C (rotate f) := by
  funext a b c d
  simp only [rotate,change,Fintype.sum_bool]
  ring

theorem change_rank (A B C D : BitMatrix K) (a : A.det≠0) (b : B.det≠0)
    (c : C.det≠0) (d : D.det≠0) (f : Tensor K) : (flat (change A B C D f)).rank=(flat f).rank := by
  have west : IsUnit (A ⊗ₖ B).det := by
    rw [Matrix.det_kronecker,isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ a) (pow_ne_zero _ b)
  have east : IsUnit (C ⊗ₖ D).transpose.det := by
    rw [Matrix.det_transpose,Matrix.det_kronecker,isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ c) (pow_ne_zero _ d)
  rw [flat_change,Matrix.rank_mul_eq_left_of_isUnit_det _ _ east,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ west]

/-- No order and no four independent invertible binary bases turn the exact
three-setting switch into a four-terminal matchgate signature. -/
theorem switch_obstruction (p : Equiv.Perm (Fin 4)) (A B C D : BitMatrix K)
    (a : A.det≠0) (b : B.det≠0) (c : C.det≠0) (d : D.det≠0) :
    ¬Gate (change A B C D (order p (switch K))) := by
  intro gate
  rcases some_contiguous (K:=K) p with bad|bad
  · exact (gate_rank_ne_three _ gate) ((change_rank _ _ _ _ a b c d _).trans bad)
  · apply (gate_rank_ne_three _ (gate_rotate _ gate))
    rw [rotate_change,change_rank _ _ _ _ d a b c,bad]

/-- The corresponding synthesis statement, applying the four boundary
maps to the purported matchgate. It permits separate bases at every terminal. -/
theorem no_realization (p : Equiv.Perm (Fin 4)) (A B C D : BitMatrix K)
    (a : A.det≠0) (b : B.det≠0) (c : C.det≠0) (d : D.det≠0)
    (f : Tensor K) (gate : Gate f) : change A B C D f≠order p (switch K) := by
  intro eq
  rcases some_contiguous (K:=K) p with bad|bad
  · rw [←eq,change_rank _ _ _ _ a b c d] at bad
    exact gate_rank_ne_three _ gate bad
  · rw [←eq,rotate_change,change_rank _ _ _ _ d a b c] at bad
    exact gate_rank_ne_three _ (gate_rotate _ gate) bad

end PhysicalPnp.ClausePinMatchgate
