import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

open Finset

namespace PrismCountAtDeletedEdge

variable {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]

def independent (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y

noncomputable def words : Finset (Finset V) := by
  classical exact univ.filter (independent G)

omit [DecidableEq V] [DecidableRel G.Adj] in
theorem mem_words (s : Finset V) : s ∈ words G ↔ independent G s := by
  classical simp [words]

noncomputable def vac (u : V) : Finset (Finset V) :=
  (words G).filter (u ∉ ·)

omit [DecidableRel G.Adj] in
theorem mem_vac (s : Finset V) (u : V) :
    s ∈ vac G u ↔ independent G s ∧ u ∉ s := by
  simp only [vac, mem_filter, mem_words]

/-- Forbid both endpoints, insert u after erasing at most five neighbors,
and retain those erased names as the second output. -/
theorem encode {u v : V} (e : G.Adj u v) (deg : G.degree u ≤ 6) :
    (vac G u ∩ vac G v).card ≤ 32 * ((vac G v).card - (vac G u ∩ vac G v).card) := by
  let D := (G.neighborFinset u).erase v
  let C := vac G u ∩ vac G v
  have d : D.card ≤ 5 := by
    dsimp [D]
    rw [card_erase_of_mem ((G.mem_neighborFinset u v).mpr e), G.card_neighborFinset_eq_degree]
    omega
  let enc := fun (s : Finset V) => (insert u (s \ D), s ∩ D)
  have maps : ∀ s ∈ C, enc s ∈ (vac G v \ C) ×ˢ D.powerset := by
    intro s hs
    obtain ⟨su,sv⟩ := mem_inter.mp hs
    obtain ⟨ok,hu⟩ := (mem_vac G s u).mp su
    have hv := ((mem_vac G s v).mp sv).2
    have free : ∀ w ∈ s \ D, ¬ G.Adj u w := by
      intro w hw h
      obtain ⟨inside,outside⟩ := mem_sdiff.mp hw
      exact outside (mem_erase.mpr ⟨fun t => hv (t ▸ inside), (G.mem_neighborFinset u w).mpr h⟩)
    apply mem_product.mpr
    refine ⟨mem_sdiff.mpr ⟨(mem_vac G _ v).mpr ⟨?_,?_⟩,?_⟩, mem_powerset.mpr (inter_subset_right)⟩
    · intro x hx y hy a
      rcases mem_insert.mp hx with rfl | hx <;> rcases mem_insert.mp hy with rfl | hy
      · exact a.ne rfl
      · exact free _ hy a
      · exact free _ hx a.symm
      · exact ok _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1 a
    · intro m
      exact (mem_insert.mp m).elim e.ne.symm (fun t => hv (mem_sdiff.mp t).1)
    · intro m
      exact ((mem_vac G _ u).mp (mem_inter.mp m).1).2 (mem_insert_self _ _)
  let inv := fun p : Finset V × Finset V => p.1.erase u ∪ p.2
  have undo : ∀ s ∈ C, inv (enc s) = s := by
    intro s hs
    have hu := ((mem_vac G s u).mp (mem_inter.mp hs).1).2
    have fresh : u ∉ s \ D := fun t => hu (mem_sdiff.mp t).1
    exact (congrArg (· ∪ s ∩ D) (erase_insert fresh)).trans (sdiff_union_inter s D)
  have step := card_le_card_of_injOn enc maps (by
    intro s hs t ht eq
    exact (undo s hs).symm.trans ((congrArg inv eq).trans (undo t ht)))
  have sub : C ⊆ vac G v := inter_subset_right
  rw [card_product,card_powerset,card_sdiff sub] at step
  rw [mul_comm]
  exact step.trans (Nat.mul_le_mul_left _ (show 2^D.card ≤ 32 by
    exact Nat.pow_le_pow_right (by decide) d))

/-- Inclusion-exclusion and the sum of the three absolute coefficients,
weighted by their actual counts. -/
theorem condition_number {u v : V} (e : G.Adj u v)
    (du : G.degree u ≤ 6) (dv : G.degree v ≤ 6) :
    (words G).card + (vac G u ∩ vac G v).card = (vac G u).card + (vac G v).card ∧
    17*((vac G u).card + (vac G v).card + (vac G u ∩ vac G v).card) ≤ 49*(words G).card := by
  have covered : vac G u ∪ vac G v = words G := by
    ext s
    simp only [mem_union,mem_vac,mem_words]
    exact ⟨fun t => t.elim And.left And.left, fun h => by
      by_cases p : u ∈ s
      · exact Or.inr ⟨h, fun q => h u p v q e⟩
      · exact Or.inl ⟨h,p⟩⟩
  have eq := card_union_add_card_inter (vac G u) (vac G v)
  rw [covered] at eq
  have a := encode G e du
  have b := encode G e.symm dv
  rw [inter_comm] at b
  have c := card_le_card (inter_subset_left (s₁ := vac G u) (s₂ := vac G v))
  have d := card_le_card (inter_subset_right (s₁ := vac G u) (s₂ := vac G v))
  omega

#print axioms condition_number

end PrismCountAtDeletedEdge
