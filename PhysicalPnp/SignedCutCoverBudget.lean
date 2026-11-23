import PhysicalPnp.SignedCutFlowCover
import PhysicalPnp.IsingTwoTrackVerifier

/-! Covering every broken unit bond costs vertices in every reference
orientation of the two-track verifier, including a genuine ground state. -/
namespace PhysicalPnp.SignedCutCoverBudget

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (order source)

def CoversBroken {V E : Type*} [DecidableEq V] (G : SignedCut.Network V E) (x : V → Bool) (C : Finset V) :=
  ∀ e, SignedCut.cost G x e ≠ 0 → G.left e ∈ C ∨ G.right e ∈ C

def incident {V E : Type*} [DecidableEq V] [Fintype E] (G : SignedCut.Network V E) (v : V) : Finset E :=
  Finset.univ.filter fun e => G.left e = v ∨ G.right e = v

theorem cover_charge {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E]
    (G : SignedCut.Network V E) (x : V → Bool) (C : Finset V) (cover : CoversBroken G x C)
    (d : ℕ) (degree : ∀ v ∈ C, (incident G v).card ≤ d) : SignedCut.energy G x ≤ d*C.card := by
  let broken := Finset.univ.filter fun e => SignedCut.cost G x e ≠ 0
  have eq : SignedCut.energy G x = broken.card := by
    rw [Finset.card_filter]
    apply Finset.sum_congr rfl
    intro e _
    have unit : SignedCut.cost G x e ≤ 1 := by
      unfold SignedCut.cost IsingSignedPatch.edgeCost HotChain.mismatch
      split_ifs <;> decide
    by_cases h : SignedCut.cost G x e = 0 <;> simp [h]
    omega
  have subset : broken ⊆ C.biUnion (incident G) := by
    intro e he
    obtain h|h := cover e (Finset.mem_filter.mp he).2
    · exact Finset.mem_biUnion.mpr ⟨G.left e, h, by simp [incident]⟩
    · exact Finset.mem_biUnion.mpr ⟨G.right e, h, by simp [incident]⟩
  calc
    SignedCut.energy G x = broken.card := eq
    _ ≤ (C.biUnion (incident G)).card := Finset.card_le_card subset
    _ ≤ ∑ v ∈ C, (incident G v).card := Finset.card_biUnion_le
    _ ≤ ∑ _v ∈ C, d := Finset.sum_le_sum degree
    _ = d*C.card := by simp [Nat.mul_comm]

theorem patch_charge (neg : IsingPatchNetwork.Cable N → Bool) (x : IsingPatchLayout.State N)
    (C : Finset (IsingPatchLayout.Spin N)) (cover : CoversBroken (SignedCut.ofPatch neg) x C) :
    IsingSignedPatch.physicalEnergy neg x ≤ 4*C.card :=
  cover_charge (SignedCut.ofPatch neg) x C cover 4 fun v _ => IsingPatchLayout.degree v

def network (F : Formula d) := SignedCut.ofPatch (IsingListPatch.cableSign (source F))

theorem base_le (F : Formula d) (x : IsingTwoTrackVerifier.State F) (C : Finset (IsingPatchLayout.Spin (order F)))
    (cover : CoversBroken (network F) x C) : IsingTwoTrackVerifier.base F ≤ 4*C.card := by
  have lo := IsingListPatch.ground_lower (source F) (g := 0) (fun _ => Nat.zero_le _) x
  exact (by simpa only [Nat.mul_zero, Nat.add_zero] using lo :
    IsingTwoTrackVerifier.base F ≤ IsingListPatch.physicalEnergy (source F) x).trans (patch_charge _ _ _ cover)

private theorem order_bounds (F : Formula d) : 3 ≤ order F ∧ 2*IsingSelectorRecords.m F ≤ order F-1 := by
  have vertex := (IsingSelectorRecords.vertex F (.inr (IsingGaugeGrid.referenceSite F))).isLt
  change 3 ≤ IsingSelectorRecords.n F + 2*(IsingSelectorRecords.oldCount F + 1) ∧
    2*(IsingSelectorRecords.oldCount F + 1) ≤ IsingSelectorRecords.n F + 2*(IsingSelectorRecords.oldCount F + 1)-1
  omega

private theorem square_bound {N m k : ℕ} (hn : 3 ≤ N) (hm : 2*m ≤ N-1) (cost : N*(N-1)-3*m ≤ 4*k) :
    (N-1)^2 ≤ 8*k := by
  let D := N-1
  have eq : N = D+1 := by dsimp [D]; omega
  have hD : 1 ≤ D := by dsimp [D]; omega
  have hd2 : D ≤ D*D := by simpa using Nat.mul_le_mul_left D hD
  have base : N*D ≤ 4*k+3*m := by dsimp [D]; omega
  rw [eq] at base
  change 2*m ≤ D at hm
  change D^2 ≤ 8*k
  nlinarith only [base, hm, hd2]

theorem square_le (F : Formula d) (x : IsingTwoTrackVerifier.State F) (C : Finset (IsingPatchLayout.Spin (order F)))
    (cover : CoversBroken (network F) x C) : (order F-1)^2 ≤ 8*C.card := by
  have bound := base_le F x C cover
  rw [IsingTwoTrackVerifier.base, IsingListPatch.baseline_formula] at bound
  exact square_bound (order_bounds F).1 (order_bounds F).2 bound

/-- Combining the degree and baseline with the existing rectangle-area
estimate eliminates the order parameter for every orientation. -/
theorem area_le (F : Formula d) (x : IsingTwoTrackVerifier.State F) (C : Finset (IsingPatchLayout.Spin (order F)))
    (cover : CoversBroken (network F) x C) :
    Fintype.card (IsingPatchLayout.Rectangle (order F)) ≤ 14580*C.card^2 := by
  have hn := (order_bounds F).1
  have scaled : 2*order F ≤ 3*(order F-1) := by omega
  have fourth := Nat.pow_le_pow_left scaled 4
  rw [mul_pow, mul_pow] at fourth
  have squares := Nat.pow_le_pow_left (square_le F x C cover) 2
  rw [← pow_mul, mul_pow] at squares
  have area := IsingSpatialWitness.area_bound (order F) (by omega)
  norm_num at fourth squares
  omega

/-- Physical covers numbered for the flow algorithm can contain repetitions. -/
def numbered {V E : Type*} (G : SignedCut.Network V E) (vertices : V ≃ Fin v) (edges : E ≃ Fin e) :
    SignedCutFlow.Signed v e :=
  ⟨fun i => vertices (G.left (edges.symm i)), fun i => vertices (G.right (edges.symm i)),
   fun i => G.negative (edges.symm i)⟩

def physicalSet {V : Type*} [DecidableEq V] (vertices : V ≃ Fin v) (C : Vector (Fin v) k) :=
  Finset.univ.image (fun i => vertices.symm (SignedCutFlow.read C i))

theorem physicalSet_card {V : Type*} [DecidableEq V] (vertices : V ≃ Fin v) (C : Vector (Fin v) k) :
    (physicalSet vertices C).card ≤ k := by
  simpa only [physicalSet, Finset.card_univ, Fintype.card_fin] using
    (Finset.card_image_le (f := fun i => vertices.symm (SignedCutFlow.read C i)) (s := Finset.univ))

theorem numbered_cover {V E : Type*} [DecidableEq V] (G : SignedCut.Network V E)
    (vertices : V ≃ Fin v) (edges : E ≃ Fin e) (x : V → Bool) (C : Vector (Fin v) k)
    (cover : SignedCutFlow.Covers (SignedCutFlow.relative (numbered G vertices edges) (x ∘ vertices.symm)) C) :
    CoversBroken G x (physicalSet vertices C) := by
  intro a bad
  have neg : (SignedCutFlow.relative (numbered G vertices edges) (x ∘ vertices.symm)).negative (edges a) = true := by
    simpa [SignedCutFlow.relative, numbered, SignedCut.cost] using bad
  have hit := (SignedCutFlow.covers_iff _ _).mp cover (edges a) neg
  simp only [SignedCutFlow.relative, numbered, Equiv.symm_apply_apply] at hit
  rcases hit with ⟨i, hi⟩ | ⟨i, hi⟩
  · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hi]⟩)
  · exact Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by simp [hi]⟩)

theorem area_of_numbered_cover (F : Formula d) (x : IsingTwoTrackVerifier.State F)
    (vertices : IsingPatchLayout.Spin (order F) ≃ Fin v) (edges : IsingPatchLayout.Bond (order F) ≃ Fin e)
    (C : Vector (Fin v) k)
    (cover : SignedCutFlow.Covers (SignedCutFlow.relative (numbered (network F) vertices edges) (x ∘ vertices.symm)) C) :
    Fintype.card (IsingPatchLayout.Rectangle (order F)) ≤ 14580*k^2 :=
  (area_le F x _ (numbered_cover _ _ _ _ _ cover)).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (physicalSet_card vertices C) _))

end PhysicalPnp.SignedCutCoverBudget
