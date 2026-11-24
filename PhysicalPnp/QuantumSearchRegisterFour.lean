import PhysicalPnp.QuantumSearchRegister

/-! A register of dimension d selects one of d disjoint four-address blocks.
The loader extends linearly to coherent superpositions of block labels. A
single fixed isometry reflects every block about its uniform vector after
the phase query. The marked address is then a computational basis vector.

The four-address identity is the N = 4, j = 1 case of equation (2) in
Boyer, Brassard, Høyer and Tapp, *Tight bounds on quantum searching*,
section 2, https://arxiv.org/pdf/quant-ph/9605034. -/
namespace PhysicalPnp.QuantumSearchRegisterFour

open QuantumSearchHybrid (State pack flip success)
open QuantumSearchRegister (Device Memory mode mode_norm finalState)
open QuantumSearchAdvice (Bits)
open private normalized overlap from PhysicalPnp.QuantumSearchFour

noncomputable section

variable {A B X : Type*} [Fintype A] [Fintype B] [Fintype X]

/-- Read the amplitudes row by row in the public block coordinates. -/
private def rows (e : A × B ≃ X) : State X ℂ ≃ₗᵢ[ℂ] State A (State B ℂ) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (e.symm.trans (Equiv.sigmaEquivProd A B).symm)).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (_ : A) (_ : B) => ℂ))

private theorem rows_apply (e : A × B ≃ X) (x : State X ℂ) (a : A) (b : B) :
    rows e x a b = x (e (a,b)) := rfl

private theorem rows_symm (e : A × B ≃ X) (x : State A (State B ℂ)) (i : X) :
    (rows e).symm x i = x (e.symm i).1 (e.symm i).2 := by
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply, ← rows_apply e ((rows e).symm x) a b, (rows e).apply_symm_apply]

/-- Append the same four-address uniform state to every memory amplitude. -/
private def appendUniform (A : Type*) [Fintype A] [DecidableEq B] (four : Fintype.card B = 4) :
    Memory A →ₗᵢ[ℂ] State A (State B ℂ) where
  toFun z := pack (fun a => z a • QuantumSearchOne.uniform (Finset.univ : Finset B))
  map_add' x y := by ext1 a; exact add_smul (x a) (y a) _
  map_smul' c x := by ext1 a; exact mul_smul c (x a) _
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    apply Finset.sum_congr rfl
    intro a _
    change ‖z a • QuantumSearchOne.uniform (Finset.univ : Finset B)‖ ^ 2 = _
    rw [norm_smul, normalized _ (by simpa using four), mul_one]

variable [DecidableEq B]

private def reflectRow (B : Type*) [Fintype B] [DecidableEq B] :
    State B ℂ ≃ₗᵢ[ℂ] State B ℂ :=
  Submodule.reflection (ℂ ∙ QuantumSearchOne.uniform (Finset.univ : Finset B))

private theorem reflect_marked (four : Fintype.card B = 4) (j : B) :
    reflectRow B (flip j (QuantumSearchOne.uniform Finset.univ)) = mode j := by
  have size : (Finset.univ : Finset B).card = 4 := by simpa using four
  rw [reflectRow, Submodule.reflection_singleton_apply,
    overlap _ size j (Finset.mem_univ _), normalized _ size]
  ext1 h
  by_cases eq : h=j
  · subst h; norm_num [PiLp.smul_apply, QuantumSearchOne.uniform, QuantumSearchHybrid.flip,
      pack, mode, EuclideanSpace.single_apply]
  · norm_num [PiLp.smul_apply, QuantumSearchOne.uniform, QuantumSearchHybrid.flip, pack,
      mode, EuclideanSpace.single_apply, eq, Ne.symm eq]

/-- A public address permutation may put the four-element blocks in any order. -/
def deviceAt (e : A × B ≃ X) (four : Fintype.card B = 4) : Device A X ℂ where
  load := (rows e).symm.toLinearIsometry.comp (appendUniform A four)
  steps _ := ((rows e).trans ((LinearIsometryEquiv.piLpCongrRight 2
    (fun _ : A => reflectRow B)).trans (rows e).symm)).toLinearIsometry

private theorem load_at (e : A × B ≃ X) (four : Fintype.card B = 4)
    (z : Memory A) (a : A) (b : B) :
    (deviceAt e four).load z (e (a,b)) = z a * QuantumSearchOne.uniform Finset.univ b := by
  change (rows e).symm (appendUniform A four z) (e (a,b)) = _
  rw [rows_symm, e.symm_apply_apply]
  rfl

variable [DecidableEq A] [DecidableEq X]

private theorem queried_row (e : A × B ≃ X) (four : Fintype.card B = 4) (a r : A) (b : B) :
    rows e (flip (e (a,b)) ((deviceAt e four).load (mode a))) r =
      if r=a then flip b (QuantumSearchOne.uniform Finset.univ) else 0 := by
  ext1 j
  rw [rows_apply]
  change (if e (r,j)=e (a,b) then -_ else _) = _
  simp only [e.injective.eq_iff, load_at]
  by_cases same : r=a
  · subst r
    simp [mode, EuclideanSpace.single_apply, QuantumSearchHybrid.flip, pack]
  · simp [same, Ne.symm same, mode, EuclideanSpace.single_apply]

/-- The entire final ket equals the marked computational basis address. -/
theorem final_modeAt (e : A × B ≃ X) (four : Fintype.card B = 4) (a : A) (b : B) :
    finalState (deviceAt e four) 1 (e (a,b)) (mode a) = mode (e (a,b)) := by
  apply (rows e).injective
  change rows e ((rows e).symm _) = _
  rw [(rows e).apply_symm_apply]
  ext1 r
  change reflectRow B (rows e (flip (e (a,b)) ((deviceAt e four).load (mode a))) r) = _
  rw [queried_row]
  by_cases same : r=a
  · subst r
    rw [if_pos rfl, reflect_marked four]
    ext1 j
    simp [rows_apply, mode, EuclideanSpace.single_apply]
  · rw [if_neg same, map_zero]
    ext1 j
    simp [rows_apply, mode, EuclideanSpace.single_apply, same, Ne.symm same]

theorem perfectAt (e : A × B ≃ X) (four : Fintype.card B = 4) (a : A) (b : B) :
    success (QuantumSearchRegister.reader (deviceAt e four) (mode a) (mode_norm a))
      1 (e (a,b)) = 1 := by
  unfold success
  rw [← QuantumSearchRegister.final_eq, final_modeAt]
  simp [mode, EuclideanSpace.single_apply]

/-- One fixed device on four addresses per retained basis mode. -/
def device (A : Type*) [Fintype A] : Device A (A × Fin 4) ℂ :=
  deviceAt (Equiv.refl _) (by simp)

theorem final_mode (i : A × Fin 4) :
    finalState (device A) 1 i (mode i.1) = mode i :=
  final_modeAt (Equiv.refl _) (by simp) i.1 i.2

theorem perfect (i : A × Fin 4) :
    success (QuantumSearchRegister.reader (device A) (mode i.1) (mode_norm i.1)) 1 i = 1 :=
  perfectAt (Equiv.refl _) (by simp) i.1 i.2

theorem targets (A : Type*) [Fintype A] : Fintype.card (A × Fin 4) = 4 * Fintype.card A := by
  simp [Nat.mul_comm]

private theorem suffix_size : Fintype.card (Bits 2) = 4 := by
  simp [Bits, Fintype.card_fun]

/-- The public address permutation concatenates the advice prefix and two suffix bits. -/
def binaryDevice (n : ℕ) : Device (Bits n) (Bits (n+2)) ℂ :=
  deviceAt (Fin.appendEquiv n 2) suffix_size

private theorem leading_append (a : Bits n) (b : Bits 2) :
    QuantumSearchOne.leading (Fin.appendEquiv n 2 (a,b)) = a :=
  funext (Fin.append_left a b)

/-- Each prefix amplitude is divided equally among its four suffixes. -/
theorem binary_load (n : ℕ) (z : Memory (Bits n)) (x : Bits (n+2)) :
    (binaryDevice n).load z x = z (QuantumSearchOne.leading x) / 2 := by
  let e := Fin.appendEquiv (α:=Bool) n 2
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective x
  rw [binaryDevice, load_at]
  rw [show QuantumSearchOne.leading (e (a,b)) = a from leading_append a b]
  simp [QuantumSearchOne.uniform, pack, div_eq_mul_inv]

set_option maxRecDepth 4096 in
private theorem address_mode (e : A × B ≃ X) (four : Fintype.card B = 4) (i : X) :
    finalState (deviceAt e four) 1 i (mode (e.symm i).1) = mode i := by
  obtain ⟨⟨a,b⟩,rfl⟩ := e.surjective i
  rw [e.symm_apply_apply]
  exact final_modeAt e four a b

set_option maxRecDepth 4096 in
theorem binary_final (n : ℕ) (x : Bits (n+2)) :
    finalState (binaryDevice n) 1 x (mode (QuantumSearchOne.leading x)) = mode x :=
  address_mode (A:=Bits n) (B:=Bits 2) (X:=Bits (n+2)) (Fin.appendEquiv n 2) suffix_size x

theorem binary_perfect (n : ℕ) (x : Bits (n+2)) :
    success (QuantumSearchRegister.reader (binaryDevice n) (mode (QuantumSearchOne.leading x))
      (mode_norm _)) 1 x = 1 := by
  unfold success
  rw [← QuantumSearchRegister.final_eq, binary_final]
  simp [mode, EuclideanSpace.single_apply]

/-- One device on 100 address qubits uses the computational basis ket of the first 98 bits. -/
theorem hundred : ∃ D : Device (Bits 98) (Bits 100) ℂ, ∀ x : Bits 100,
    success (QuantumSearchRegister.reader D (mode (QuantumSearchOne.leading x))
      (mode_norm _)) 1 x = 1 :=
  ⟨binaryDevice 98, binary_perfect 98⟩

end
end PhysicalPnp.QuantumSearchRegisterFour
