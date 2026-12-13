import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/- Coefficients are vectors in the public row index space V.
   r x evaluates a combination on x. The constant is included in a x.
   In binary applications the hidden codimension-one base is ker b. -/
namespace CoefficientsOfAffineIdentities

variable {F V X J : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype J]
variable (a : X → J → F) (r : X → V →ₗ[F] F)

def identities (s : J → V) : Prop :=
  ∀ x, ∑ j, a x j * r x (s j) = 0

def supported : Submodule F V :=
  Submodule.span F {v | ∃ s : J → V, identities a r s ∧ ∃ j, s j = v}

theorem generators (G : Set V)
    (kill : ∀ v ∈ G, ∃ p : J → F, (∃ i, p i = 1) ∧
      ∀ x, (∑ j, a x j * p j) * r x v = 0) :
    Submodule.span F G ≤ supported a r := by
  refine Submodule.span_le.mpr ?_
  intro v hv
  obtain ⟨p, ⟨i, hi⟩, hp⟩ := kill v hv
  apply Submodule.subset_span
  refine ⟨fun j => p j • v, ?_, i, ?_⟩
  · intro x
    simpa only [map_smul, smul_eq_mul, Finset.sum_mul, mul_assoc] using hp x
  · change p i • v = v
    rw [hi, one_smul]

variable (b : V →ₗ[F] F)

def determining : Prop :=
  ∀ p : J → F, (∀ x, r x = b → ∑ j, a x j * p j = 0) → ∀ i, p i = 0

theorem rejected (enough : determining a r b) :
    supported a r ≤ LinearMap.ker b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, hs, i, rfl⟩
  apply LinearMap.mem_ker.mpr
  apply enough (fun j => b (s j)) _ i
  intro x hx
  rw [← hx]
  exact hs x

theorem recovered (G : Set V) (base : Submodule.span F G = LinearMap.ker b)
    (kill : ∀ v ∈ G, ∃ p : J → F, (∃ i, p i = 1) ∧
      ∀ x, (∑ j, a x j * p j) * r x v = 0)
    (enough : determining a r b) :
    supported a r = LinearMap.ker b := by
  apply le_antisymm (rejected a r b enough)
  rw [← base]
  exact generators a r G kill

/- Completeness is a separate hypothesis, obtained in the note from
   degree-three vanishing in a reduced binary base with no linear rows. -/
theorem necessary
    (lift : ∀ p : J → F, (∀ x, r x = b → ∑ j, a x j * p j = 0) →
      ∃ s : J → V, identities a r s ∧ ∀ i, b (s i) = p i)
    (contained : supported a r ≤ LinearMap.ker b) :
    determining a r b := by
  intro p hp i
  obtain ⟨s, hs, h⟩ := lift p hp
  have hmem : s i ∈ supported a r :=
    Submodule.subset_span ⟨s, hs, i, rfl⟩
  rw [← h i]
  exact LinearMap.mem_ker.mp (contained hmem)

#print axioms generators
#print axioms rejected
#print axioms recovered
#print axioms necessary
end CoefficientsOfAffineIdentities
