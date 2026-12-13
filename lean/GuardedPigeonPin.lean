import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Card

/- If every local color assignment used in the signed span argument
   has the same affine score, the entire score on a second pigeon
   must be constant off the pinned color. -/
namespace GuardedPigeonPin

theorem contrast {C J : Type} [Fintype J] [DecidableEq J]
    (anchor b : C) (v : J → C → ZMod 2) (j : J)
    (h : (∑ i, v i (if i = j then b else anchor)) = ∑ i, v i anchor) :
    v j b = v j anchor := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ (fun i => v i anchor) (Finset.mem_univ j)] at h
  have eq : (∑ i ∈ Finset.univ.erase j, v i (if i = j then b else anchor)) =
      ∑ i ∈ Finset.univ.erase j, v i anchor := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    simp only [if_neg (Finset.ne_of_mem_erase hi)]
  rw [eq, if_pos rfl] at h
  exact add_right_cancel h

theorem unpinnedOwner {C J : Type} [Fintype J] [DecidableEq J] [DecidableEq C]
    (A : Set C) (anchor : C)
    (wide : A.Nontrivial) (u : C → ZMod 2) (v : J → C → ZMod 2) (k : ZMod 2)
    (base : ∀ a ∈ A, u a + ∑ i, v i anchor = k)
    (one : ∀ a ∈ A, ∀ j b, b ≠ a →
      u a + ∑ i, v i (if i = j then b else anchor) = k) :
    ∀ j b c, v j b = v j c := by
  intro j b c
  obtain ⟨x, hx, y, hy, nxy⟩ := wide
  have move : ∀ t, v j t = v j anchor := by
    intro t
    obtain ⟨a, ha, ht⟩ : ∃ a ∈ A, t ≠ a := by
      by_cases h : t = x
      · exact ⟨y, hy, h.symm ▸ nxy⟩
      · exact ⟨x, hx, h⟩
    exact contrast anchor t v j (add_left_cancel ((one a ha j t ht).trans (base a ha).symm))
  exact (move b).trans (move c).symm

#print axioms contrast
#print axioms unpinnedOwner

end GuardedPigeonPin
