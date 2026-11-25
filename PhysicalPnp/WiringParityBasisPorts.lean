import PhysicalPnp.WiringParityBasisEdge

/-! The shared-incidence obstruction in arbitrary port order. Individual
vertices may choose their own support parity. -/
namespace PhysicalPnp.WiringParityBasis

variable {K : Type*} [Field K]

def mounted (A : Fin 3 → Binary K) : Tensor K → Tensor K := change (A 0) (A 1) (A 2)

private theorem rotate_definite {f : Tensor K} (h : Definite f) : Definite (fun x y z => f z x y) := by
  obtain ⟨p,support⟩ := h
  refine ⟨p,fun x y z off => support z x y ?_⟩
  rwa [show ((z ^^ x) ^^ y)=((x ^^ y) ^^ z) by cases x <;> cases y <;> cases z <;> rfl]

private theorem rotate_exactOne {A B C : Binary K} (h : Definite (change A B C (exactOne K))) :
    Definite (change B C A (exactOne K)) := by
  have eq : change B C A (exactOne K) = fun x y z => change A B C (exactOne K) z x y := by
    funext x y z; simp only [change_exactOne]; ring
  rw [eq]; exact rotate_definite h

private theorem rotate_copy {A B C : Binary K} (h : Definite (change A B C (copy K))) :
    Definite (change B C A (copy K)) := by
  have eq : change B C A (copy K) = fun x y z => change A B C (copy K) z x y := by
    funext x y z; simp only [change_copy]; ring
  rw [eq]; exact rotate_definite h

theorem exactOne_port (A : Fin 3 → Binary K) (regular : ∀ i,(A i).det≠0)
    (h : Definite (mounted A (exactOne K))) (i : Fin 3) : 2*A i false false*A i true false=0 := by
  fin_cases i
  · exact exactOne_axis _ _ _ (regular 1) (regular 2) h
  · exact exactOne_axis _ _ _ (regular 2) (regular 0) (rotate_exactOne h)
  · exact exactOne_axis _ _ _ (regular 0) (regular 1) (rotate_exactOne (rotate_exactOne h))

theorem copy_port (A : Fin 3 → Binary K) (regular : ∀ i,(A i).det≠0)
    (h : Definite (mounted A (copy K))) (i : Fin 3) : permanent (A i)=0 := by
  fin_cases i
  · exact copy_permanent _ _ _ (regular 1) (regular 2) h
  · exact copy_permanent _ _ _ (regular 2) (regular 0) (rotate_copy h)
  · exact copy_permanent _ _ _ (regular 0) (regular 1) (rotate_copy (rotate_copy h))

theorem incidence (A B : Fin 3 → Binary K) (i j : Fin 3) (paired : B j=dual (A i))
    (a : ∀ t,(A t).det≠0) (b : ∀ t,(B t).det≠0) :
    ¬(Definite (mounted A (exactOne K)) ∧ Definite (mounted B (copy K))) := by
  rintro ⟨clause,variableVertex⟩
  have p := copy_port B b variableVertex j
  rw [paired,permanent_dual _ (a i),div_eq_zero_iff] at p
  exact incompatible_measures _ (a i) (p.resolve_right (pow_ne_zero _ (a i))) (exactOne_port A a clause i)

end PhysicalPnp.WiringParityBasis
