import PhysicalPnp.ClauseLinearTwoProbeSystem
import PhysicalPnp.ClauseLinearTwoProbeHall

/-! Both-site conditioned binary feasibility holds on every proper linear
3-CNF. The constructive signed binary solver returns a vector for each test.
Satisfying the untouched ternary clauses requires a separate check. -/
namespace PhysicalPnp.ClauseLinearTwoProbe
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLinearProbe (Proper Linear names)
open ClausePairBlindRestriction (row restrict)

theorem touched_model (F : Formula n) (proper : Proper F) (linear : Linear F)
    (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (distinct : i≠j) :
    ∃x : Fin n→Bool,x i=a ∧ x j=b ∧
      ∀c∈F,(support c ∩ {i,j}).Nonempty → c.eval x=true := by
  classical
  let P : Finset (Fin n) := {i,j}
  have two : P.card=2 := by simp [P,distinct]
  obtain ⟨pick,unique,free⟩ := representatives F proper linear P two
  let sign (c : ↥(touched F P)) := decide ((pick c,true)∈c.val)
  have literal (c : ↥(touched F P)) : (pick c,sign c)∈c.val := by
    have present := List.mem_toFinset.mp (Finset.mem_sdiff.mp (free c)).1
    obtain ⟨⟨v,e⟩,member,eq⟩ := List.mem_map.mp present
    change v=pick c at eq
    subst v
    by_cases positive : (pick c,true)∈c.val
    · simp [sign,positive]
    · cases e <;> simp_all [sign]
  let extension := Function.extend pick sign (fun _=>false)
  let x := fun v=>if v=i then a else if v=j then b else extension v
  refine ⟨x,by simp [x],by simp [x,distinct.symm],?_⟩
  intro c member hit
  let occurrence : ↥(touched F P) := ⟨c,(mem_touched F P c).mpr ⟨member,hit⟩⟩
  have off := (Finset.mem_sdiff.mp (free occurrence)).2
  have neI : pick occurrence≠i := fun eq=>off (by simp [P,eq])
  have neJ : pick occurrence≠j := fun eq=>off (by simp [P,eq])
  have value : x (pick occurrence)=sign occurrence := by
    rw [show x (pick occurrence)=extension (pick occurrence) by simp [x,neI,neJ]]
    exact congrFun (Function.extend_comp unique sign (fun _=>false)) occurrence
  apply List.any_eq_true.mpr
  exact ⟨(pick occurrence,sign occurrence),literal occurrence,by simp [value]⟩

private theorem unchanged (u : Fin n) (b : Bool) (c : CNF.Clause (Fin n)) (away : u∉support c) :
    row u b c=some c := by
  have off (l : Fin n×Bool) (hl : l∈c) : l.1≠u :=
    fun eq=>away (eq ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hl))
  have noLit : (u,b)∉c := fun h=>off (u,b) h rfl
  rw [row,if_neg noLit,List.filter_eq_self.mpr (fun l hl=>decide_eq_true (off l hl))]

theorem feasible (F : Formula n) (proper : Proper F) (linear : Linear F)
    (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (distinct : i≠j) :
    ∃x,Feasible F i a j b x := by
  obtain ⟨x,hi,hj,satisfied⟩ := touched_model F proper linear i a j b distinct
  refine ⟨x,hi,hj,?_⟩
  intro r hr short
  obtain ⟨d,hd,second⟩ := List.mem_filterMap.mp hr
  obtain ⟨c,mc,first⟩ := List.mem_filterMap.mp hd
  by_cases ht : (support c ∩ {i,j}).Nonempty
  · have u := ClausePairBlindRestriction.eval_row i a x c
    have v := ClausePairBlindRestriction.eval_row j b x d
    rw [first,←hi,Function.update_eq_self] at u
    rw [second,←hj,Function.update_eq_self] at v
    exact v.trans (u.trans (satisfied c mc ht))
  · have awayI : i∉support c := fun h=>ht ⟨i,Finset.mem_inter.mpr ⟨h,by simp⟩⟩
    have awayJ : j∉support c := fun h=>ht ⟨j,Finset.mem_inter.mpr ⟨h,by simp⟩⟩
    obtain rfl := Option.some.inj (first.symm.trans (unchanged i a c awayI))
    have same := Option.some.inj (second.symm.trans (unchanged j b d awayJ))
    have width := (proper d mc).2
    rw [same,width] at short
    omega

theorem impossible_false (F : Formula n) (proper : Proper F) (linear : Linear F)
    (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (distinct : i≠j) : impossible F i a j b=false :=
  Bool.eq_false_iff.mpr (fun excluded=>(impossible_iff F i a j b).mp excluded (feasible F proper linear i a j b distinct))

/-- The public solver actually returns a vector obeying both pins and every
retained clause on this family, for all four sign choices. -/
theorem returns (F : Formula n) (proper : Proper F) (linear : Linear F)
    (i : Fin n) (a : Bool) (j : Fin n) (b : Bool) (distinct : i≠j) :
    ∃ v,candidate F i a j b=some v ∧ Feasible F i a j b v.get := by
  have h := impossible_false F proper linear i a j b distinct
  cases result : candidate F i a j b with
  | none => simp [impossible,result] at h
  | some v => exact ⟨v,rfl,(system_iff ..).mp (GroundReadoutBinarySolver.sound _ v result)⟩

end PhysicalPnp.ClauseLinearTwoProbe
