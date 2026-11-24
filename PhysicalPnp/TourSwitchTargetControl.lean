import PhysicalPnp.TourSwitchTargetRaw

/-! One optional permutation swaps two disjoint pairs. Its target swaps
only the first pair. Relaxing the named switch to per-row choices gives a
tour anyway. The synchronized regular raw word correctly rejects. -/
namespace PhysicalPnp.TourSwitchTarget.Control

open Equiv Equiv.Perm TourSwitchLayers
open TourSwitchFlagClock (selected)

def generator : Fin 1 → Perm (Fin 4) := fun _ => Equiv.swap 0 1 * Equiv.swap 2 3
def target : Perm (Fin 4) := Equiv.swap 0 1

theorem no_subset : ¬∃ f, selected generator f = target := by
  rintro ⟨f,h⟩
  cases yes : f 0
  · have no := Equiv.congr_fun h 0
    simp [selected,generator,target,List.ofFn_succ,runList,yes] at no
  · have no := Equiv.congr_fun h 2
    simp [selected,generator,target,List.ofFn_succ,runList,mul_apply,yes] at no

theorem raw_reject : (TourSwitchRawBranch.solve (word generator target)).isSome=false :=
  Bool.eq_false_iff.mpr (fun yes => no_subset ((raw_iff generator target).1 yes))

private def partialGenerator : Fin 1 → Perm (Fin 4) := fun _=>target

private theorem partial_hits : selected partialGenerator (fun _=>true)=target := by
  simp [partialGenerator,selected,List.ofFn_succ,runList]

/-- Here the graph under test is the full physical clock ring before any
of its common-bit constraints have been enforced by subdivision. -/
theorem relaxed_accept :
    TourSwitchFlagSplice.OrdinaryTour (TourSwitchFlagClock.clock (program generator target))
      (TourSwitchFlagClock.full (program generator target)) := by
  let q := lift (fun j => (program partialGenerator target j).eval (fun _=>true))
  have tour : q.IsCycleOn Set.univ := by
    dsimp only [q]
    rw [← TourSwitchFlagClock.clock_selected]
    exact (product_iff partialGenerator target _).2 partial_hits
  refine ⟨q,?_,tour⟩
  change ∀u, q u = TourSwitchFlagClock.clock (program generator target) u ∨
    q u = TourSwitchFlagClock.full (program generator target) u
  decide +kernel

end PhysicalPnp.TourSwitchTarget.Control
