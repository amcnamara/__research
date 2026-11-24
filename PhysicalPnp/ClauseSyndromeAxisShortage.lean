import PhysicalPnp.ClauseSyndromeAxisTrial

/-! A rejected flow trial returns an explicit subset of the original target
coordinates with fewer incident cells than requests. -/
namespace PhysicalPnp.ClauseSyndrome.Axis

open private complement_count from PhysicalPnp.ClauseSyndromeAxisFlow

def Flow.obstruction (link : Fin d→Fin m→Bool) :=
  Flow.select ((Flow.report link).side∘Flow.row m)

theorem Flow.shortage (link : Fin d→Fin m→Bool) (bad : Flow.test link=false) :
    (Flow.cone link (Flow.obstruction link)).card < (Flow.obstruction link).card := by
  let out := Flow.report link
  let R := Flow.obstruction link
  let C := Flow.select (out.side∘Flow.col d)
  have cert := (SignedCutFlow.solve_spec (Flow.graph link) _ _ (Flow.distinct d m)).1
  have cost : out.value=Flow.off (out.side∘Flow.row m)+C.card+Flow.crossing link R C :=
    cert.tight.symm.trans (Flow.capacity link out.side cert.source cert.sink)
  have insufficient : out.value<d := by simpa [Flow.test,out] using bad
  have contained : Flow.cone link R⊆C := by
    by_contra other
    have big := Flow.open_cost link R C other
    omega
  have cap := Finset.card_le_card contained
  have total : Flow.off (out.side∘Flow.row m)+R.card=d := complement_count _
  change (Flow.cone link R).card<R.card
  omega

def shortage (cs : List (Cell r)) (t : Signal r) : Option (Signal r) :=
  let a := incidence cs t
  let ans := Flow.report (atCell a)
  if (requests t).length≤ans.value then none else
    let S := Flow.select (ans.side∘Flow.row cs.length)
    some (S.image (requests t).get)

theorem shortage_none (cs : List (Cell r)) (t : Signal r) :
    (shortage cs t).isNone=(fit cs t).value := by
  simp [shortage,fit]
  split <;> simp_all

theorem shortage_checked (cs : List (Cell r)) (t bad : Signal r) (reported : shortage cs t=some bad) :
    bad⊆t ∧ (bad.biUnion (neighbors cs)).card<bad.card := by
  let a := incidence cs t
  let link := atCell a
  let S := Flow.obstruction link
  by_cases good : (requests t).length≤(Flow.report link).value
  · simp only [shortage,show atCell (incidence cs t)=link from rfl,good,if_pos,reduceCtorEq] at reported
  · have eq : S.image (requests t).get=bad := by simpa only [shortage,show atCell (incidence cs t)=link from rfl,good,
        if_false,Option.some.injEq,S,Flow.obstruction] using reported
    subst bad
    have inj : Function.Injective (requests t).get := fun i j h=>
      (numbering t).injective (Subtype.ext h)
    have neigh : (S.image (requests t).get).biUnion (neighbors cs)=Flow.cone link S := by
      ext j
      simp only [Finset.mem_biUnion,Finset.mem_image,Flow.cone,Flow.select,Finset.mem_filter,
        Finset.mem_univ,true_and,neighbors,link,a,incidence_iff,numbering_apply]
      constructor
      · rintro ⟨v,⟨i,hi,rfl⟩,yes⟩; exact ⟨i,hi,yes⟩
      · rintro ⟨i,hi,yes⟩; exact ⟨_,⟨i,hi,rfl⟩,yes⟩
    refine ⟨?_,?_⟩
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact (numbering t i).property
    · rw [neigh,Finset.card_image_of_injective _ inj]
      exact Flow.shortage link (by simpa only [Flow.test,decide_eq_false_iff_not] using good)

end PhysicalPnp.ClauseSyndrome.Axis
