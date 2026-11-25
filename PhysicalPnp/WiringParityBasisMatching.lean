import PhysicalPnp.WiringParityBasisPorts
import Mathlib.Combinatorics.SimpleGraph.Matching

/-! A weighted sum over actual perfect matchings has definite parity for
three distinct external vertices, in every characteristic. -/
namespace PhysicalPnp.WiringParityBasis.Matching

def retained (x y z : Bool) : Finset (Fin 3) :=
  Finset.univ.filter (fun i => !(![x,y,z] i))

private theorem retained_count (x y z : Bool) : (retained x y z).card+(x.toNat+y.toNat+z.toNat)=3 := by
  cases x <;> cases y <;> cases z <;> decide

private theorem deleted_parity (x y z : Bool) :
    ((x ^^ y) ^^ z) = decide ((x.toNat+y.toNat+z.toNat)%2=1) := by
  cases x <;> cases y <;> cases z <;> decide

abbrev Vertices (I : Type*) (x y z : Bool) := I ⊕ ↥(retained x y z)

def remaining (G : SimpleGraph (I ⊕ Fin 3)) (x y z : Bool) : SimpleGraph (Vertices I x y z) :=
  G.comap (Sum.map id Subtype.val)

abbrev Cover (G : SimpleGraph (I ⊕ Fin 3)) (x y z : Bool) :=
  {M : (remaining G x y z).Subgraph // M.IsPerfectMatching}

theorem parity [Fintype I] (G : SimpleGraph (I ⊕ Fin 3)) (x y z : Bool) (m : Cover G x y z) :
    ((x ^^ y) ^^ z)=decide ((Fintype.card I+3)%2=1) := by
  obtain ⟨k,h⟩ := m.property.even_card
  change Fintype.card (I ⊕ ↥(retained x y z))=k+k at h
  rw [Fintype.card_sum,Fintype.card_coe] at h
  have count := retained_count x y z
  rw [deleted_parity,show (x.toNat+y.toNat+z.toNat)%2=(Fintype.card I+3)%2 by omega]

noncomputable def signature [Fintype I] [AddCommMonoid K] (G : SimpleGraph (I ⊕ Fin 3))
    (weight : ∀ x y z,Cover G x y z → K) : Tensor K := by
  classical
  exact fun x y z => ∑ m : Cover G x y z,weight x y z m

theorem definite [Fintype I] [AddCommMonoid K] (G : SimpleGraph (I ⊕ Fin 3))
    (weight : ∀ x y z,Cover G x y z → K) : Definite (signature G weight) := by
  classical
  refine ⟨decide ((Fintype.card I+3)%2=1),?_⟩
  intro x y z off
  apply Finset.sum_eq_zero
  intro m _
  exact (off (parity G x y z m)).elim

/-- The model permits arbitrary finite graphs and a weight for each
matching. It includes planar graphs with weights given by edge products. -/
def Realized [AddCommMonoid K] (f : Tensor K) : Prop :=
  ∃ (k : ℕ) (G : SimpleGraph (Fin k ⊕ Fin 3)) (weight : ∀ x y z,Cover G x y z → K),f=signature G weight

theorem realized_definite [AddCommMonoid K] {f : Tensor K} (h : Realized f) : Definite f := by
  obtain ⟨_,G,w,rfl⟩ := h
  exact definite G w

theorem incompatible [Field K] (A B : Fin 3 → Binary K) (i j : Fin 3) (paired : B j=dual (A i))
    (a : ∀ t,(A t).det≠0) (b : ∀ t,(B t).det≠0) :
    ¬(Realized (mounted A (exactOne K)) ∧ Realized (mounted B (copy K))) := by
  rintro ⟨left,right⟩
  exact incidence A B i j paired a b ⟨realized_definite left,realized_definite right⟩

end PhysicalPnp.WiringParityBasis.Matching
