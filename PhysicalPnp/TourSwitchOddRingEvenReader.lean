import PhysicalPnp.TourSwitchOddRingEvenFailure
import PhysicalPnp.TourSwitchExceptionalGraphReader
import PhysicalPnp.TourSwitchTranslationExceptionalWork
import PhysicalPnp.TourSwitchTranslationMatched

/-! Run the supplied-chart solver on the very same even-sign NO matrices
that force the general raw reader to visit every binary leaf. -/
namespace PhysicalPnp.TourSwitchOddRingEvenFailure

open TourSwitchOddRing (Lane Vertex side)
open TourSwitchTranslation (Layer)
abbrev last (k : ℕ) := 2*index k+2
def first (k : ℕ) : TourSwitchExceptionalGraph.Pair (last k) :=
  TourSwitchExceptionalGraph.rotated (defect k)
def suffix (k : ℕ) : Fin (last k)→Layer (last k) := fun _=>⟨false,0,1⟩
def tables (k : ℕ) (f : Bool) := TourSwitchMerge.initial (first k f)

theorem presents (k : ℕ) (e : Fin n ≃ Vertex (index k)) :
    TourSwitchExceptionalGraph.Presents (TourSwitchOddRing.matrix e (layers k)) e.symm (first k) (suffix k) := by
  rintro ⟨i,x⟩ ⟨j,y⟩
  simp only [TourSwitchOddRing.matrix,Equiv.apply_symm_apply]
  refine Fin.cases ?_ (fun z=>?_) i
  · simp [TourSwitchOddRing.edge,TourSwitchExceptionalGraph.edge,TourSwitchExceptionalGraph.transitions,
      layers,first,TourSwitchExceptionalGraph.rotated,TourSwitchOddRing.rot,Equiv.Perm.mul_apply]
  · simp [TourSwitchOddRing.edge,TourSwitchExceptionalGraph.edge,TourSwitchExceptionalGraph.transitions,
      layers,suffix,TourSwitchTranslation.Layer.motion,TourSwitchTranslation.Motion.perm,
      TourSwitchTranslation.Layer.pick,TourSwitchTranslation.signed,TourSwitchOddRing.rot,finRotate_succ_apply]

theorem supplied (k : ℕ) (e : Fin (n+1) ≃ Vertex (index k)) (hint : Option (List ℕ)) :
    let s:=side (index k)
    let w:=TourSwitchWord.encode (TourSwitchOddRing.matrix e (layers k))
    let job:=TourSwitchTranslationExceptional.report (tables k) (List.ofFn (suffix k))
    TourSwitchExceptionalGraph.run e.symm (tables k) (suffix k)=none ∧
      job.tests≤2*s ∧ job.work≤42*s*s+150*(s+1)^3 ∧
      TourSwitchBranch.failureFloor (n+1) s≤(TourSwitchHybrid.reportWith hint w).work := by
  have stored (f : Bool) : TourSwitchMerge.Stores (tables k f) (first k f) := TourSwitchMerge.initial_stores _
  have good (i : Fin (last k)) : TourSwitchTranslation.linked (suffix k i)=true :=
    TourSwitchTranslation.linked_consecutive false 0
  have correct:=TourSwitchExceptionalGraph.run_iff (tables k) (first k) stored (suffix k) (presents k e)
    (TourSwitchExceptionalGraph.rotated_linked _) good
  refine ⟨?_,TourSwitchTranslationExceptional.tests _ _,?_,raw_failure k e hint⟩
  · cases hit : TourSwitchExceptionalGraph.run e.symm (tables k) (suffix k) with
    | none=>rfl
    | some out=>exact False.elim (no_tour k e (correct.1 (by rw [hit]; rfl)))
  · simpa only [List.length_ofFn] using TourSwitchTranslationExceptional.cubic (tables k) (List.ofFn (suffix k))

end PhysicalPnp.TourSwitchOddRingEvenFailure
