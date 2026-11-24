import PhysicalPnp.TourSwitchFlagSync
import PhysicalPnp.TourSwitchRegularizationRaw

/-! Emit the public unweighted adjacency word of a union of two permutations.
Repeated destinations give one arc. Incoming degree obeys the same bound
because the inverse permutations list all its possible predecessors. -/
namespace PhysicalPnp.TourSwitchFlagSync

open Equiv Equiv.Perm
open TourSwitchRegularization (Bounded HasTour neighborsCount)
open TourSwitchFlagSplice (OrdinaryTour)

def unionGraph [DecidableEq V] (A B : Perm V) (x y : V) := decide (y=A x ∨ y=B x)

private theorem at_most_two [Fintype V] [DecidableEq V] (f : V→Bool) (a b : V)
    (bound : ∀x,f x=true→x=a ∨ x=b) : neighborsCount f≤2 := by
  apply (Finset.card_le_card (t:={a,b}) ?_).trans Finset.card_le_two
  intro x hx
  simpa using bound x (Finset.mem_filter.mp hx).2

theorem union_bounded [Fintype V] [DecidableEq V] (A B : Perm V) : Bounded (unionGraph A B) := by
  intro x
  refine ⟨at_most_two _ (A x) (B x) (fun y h=>of_decide_eq_true h),
    at_most_two _ (A.symm x) (B.symm x) ?_⟩
  intro y hit
  rcases of_decide_eq_true hit with eq|eq
  · exact Or.inl (A.eq_symm_apply.mpr eq.symm)
  · exact Or.inr (B.eq_symm_apply.mpr eq.symm)

theorem union_tour [DecidableEq V] (A B : Perm V) : HasTour (unionGraph A B) ↔ OrdinaryTour A B := by
  simp only [HasTour,TourSwitchRegularization.Cover,OrdinaryTour,TourSwitchFlagSplice.Legal,
    unionGraph,decide_eq_true_eq]

def ordinaryWord (A B : Perm (Fin n)) := TourSwitchRegularization.word (unionGraph A B)

theorem ordinaryWord_iff (A B : Perm (Fin n)) :
    (TourSwitchRawBranch.solve (ordinaryWord A B)).isSome=true ↔ OrdinaryTour A B :=
  (TourSwitchRegularization.word_iff _ (union_bounded A B)).trans (union_tour A B)

theorem ordinaryWord_regular (A B : Perm (Fin n)) : (TourSwitchWord.decode (ordinaryWord A B)).isSome=true :=
  TourSwitchRegularization.word_regular _ (union_bounded A B)

theorem ordinaryWord_size (A B : Perm (Fin n)) : (ordinaryWord A B).length≤(max 5 n)^2 :=
  TourSwitchRegularization.word_size _ (union_bounded A B)

end PhysicalPnp.TourSwitchFlagSync
