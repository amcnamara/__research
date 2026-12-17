import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Submodule.Basic

/-!
A coarse closed domain remains closed after identifying pairs.
One local projection per maximal surviving tag suffices for injectivity.
-/

namespace RecoveringTheOldMomentKernel
open Finset

theorem size {s t v : ℕ} (cost : 4*v ≤ 4*s + 7*t)
    (expansion : t ≠ 0 → 39*t < 20*v) : t ≤ 5*s ∧ v ≤ 10*s := by
  by_cases h : t = 0
  · omega
  have := expansion h
  omega

theorem afterPairs {j r c w : ℕ} (outside : 0 < j)
    (fresh : 7*(j+r) < 4*(w+r+c))
    (used : c ≤ r) (far : 2 ≤ c → 50*c ≤ j+r) :
    3*j < 2*w := by
  by_cases h : 2 ≤ c
  · have := far h
    omega
  · omega

variable {V W : Type} [DecidableEq V] [DecidableEq W]

/-- The target avoids every changed site. The comparison domain may be altered. -/
theorem common (p : V → W) (h g c : Finset V)
    (fixed : ∀ v ∈ h, v ∉ c) (alone : ∀ v ∈ h, ∀ u, p u = p v → u = v) :
    h.image p ∩ (g \ c).image p = (h ∩ g).image p := by
  ext w
  simp only [mem_inter,mem_image,mem_sdiff]
  constructor
  · rintro ⟨⟨v,hv,rfl⟩,⟨u,⟨hu,_⟩,he⟩⟩
    have := alone v hv u he
    exact ⟨v,⟨hv,this ▸ hu⟩,rfl⟩
  · rintro ⟨v,⟨hv,hg⟩,rfl⟩
    exact ⟨⟨v,hv,rfl⟩,⟨v,⟨hg,fixed v hv⟩,rfl⟩⟩

omit [DecidableEq V] in
/-- All tags are represented in one module by extension by zero.
For each h the composed projection kills terms from domains not containing h.
The selected representation may be different for every h. -/
theorem detect {A : Type} [AddCommMonoid A]
    (s : Finset (Finset V)) (f : Finset V → A)
    (test : ∀ h ∈ s,
      ∃ p : Finset V → A →+ A, p h (f h) = f h ∧
        (∀ g ∈ s, ¬h ⊆ g → p g (f g) = 0) ∧
        ∑ g ∈ s, p g (f g) = 0) :
    ∀ h ∈ s, f h = 0 := by
  classical
  by_contra! fail
  obtain ⟨i, hi, hfi⟩ := fail
  let t := s.filter (fun g => f g ≠ 0)
  have ti : i ∈ t := mem_filter.mpr ⟨hi,hfi⟩
  obtain ⟨h,hh,hmax⟩ := exists_max_image t card ⟨i,ti⟩
  obtain ⟨hs,hnz⟩ := mem_filter.mp hh
  obtain ⟨p,diag,below,hzero⟩ := test h hs
  apply hnz
  rw [sum_eq_single_of_mem h hs,diag] at hzero
  · exact hzero
  intro g hg ne
  by_cases small : h ⊆ g
  · by_cases vanish : f g = 0
    · rw [vanish,map_zero]
    have gt : h.card < g.card := card_lt_card ⟨small,fun inv => ne (Subset.antisymm inv small)⟩
    exact (not_lt.mpr (hmax g (mem_filter.mpr ⟨hg,vanish⟩)) gt).elim
  exact below g hg small

#print axioms size
#print axioms afterPairs
#print axioms common
#print axioms detect
end RecoveringTheOldMomentKernel
