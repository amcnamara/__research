import PhysicalPnp.ClausePairProbe
import PhysicalPnp.ClausePairBlindCover
import PhysicalPnp.ClausePairObservation
import PhysicalPnp.ClauseLocalBlocksPresentation

/-! The all-sites probe finds the forbidden pin even among unrelated clauses
and under arbitrary literal permutations. The 13-clause matched pair gives
a public refutation on its unsatisfiable setting. -/
namespace PhysicalPnp.ClausePairProbe

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClausePairBlindRestriction (restrict row)
open private clause_perm from PhysicalPnp.ClauseLocalBlocksPresentation

private theorem touched (F : Formula n) (i : Fin n) (b : Bool) (x : Fin n→Bool)
    (small : Feasible (restrict F i b) i b x) (c : CNF.Clause (Fin n)) (mem : c∈F)
    (width : c.length≤3) (present : i∈c.map Prod.fst) : c.eval x=true := by
  have equal := ClausePairBlindRestriction.eval_row i b x c
  have fixed : Function.update x i b=x := by rw [←small.1,Function.update_eq_self]
  rw [fixed] at equal
  cases h : row i b c with
  | none => rw [h] at equal; exact equal.symm
  | some d =>
    have short : d.length≤2 := by
      unfold row at h
      split at h
      · contradiction
      · obtain rfl := Option.some.inj h
        obtain ⟨l,ml,eq⟩ := List.mem_map.mp present
        have lt : (c.filter (fun t=>decide (t.1≠i))).length<c.length :=
          List.length_filter_lt_length_iff_exists.mpr ⟨l,ml,by simp [eq]⟩
        omega
    have kept : d∈restrict F i b := List.mem_filterMap.mpr ⟨c,mem,h⟩
    rw [h] at equal
    exact equal.symm.trans (small.2 d kept short)

/-- Every protected clause becomes binary at the tested site. Its variables
may have any public names, and its clauses appear anywhere among other records. -/
theorem mounted (F : Formula n) (G : Formula k) (e : Fin k→Fin n) (j : Fin k) (b : Bool)
    (rows : ∀c∈G,∃d∈F,(c.relabel e).Perm d)
    (pivot : ∀c∈G,c.length≤3 ∧ j∈c.map Prod.fst)
    (excludes : ∀z : Fin k→Bool,z j=b → G.eval z=false) :
    impossible F (e j) b=true := by
  apply (impossible_iff ..).mpr
  rintro ⟨x,feasible⟩
  have all : G.eval (x∘e)=true := by
    apply List.all_eq_true.mpr
    intro c mc
    obtain ⟨d,md,p⟩ := rows c mc
    obtain ⟨width,names⟩ := pivot c mc
    obtain ⟨lit,hl,label⟩ := List.mem_map.mp names
    have seen : e j∈d.map Prod.fst := by
      apply (p.map Prod.fst).mem_iff.mp
      rw [←label]
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨lit,hl,rfl⟩,rfl⟩
    have len : d.length≤3 := p.length_eq ▸ (show (c.relabel e).length≤3 by simpa [CNF.Clause.relabel])
    exact CNF.Clause.eval_relabel.symm.trans (((clause_perm _ _ p).2 x).trans (touched F (e j) b x feasible d md len seen))
  exact Bool.noConfusion (all.symm.trans (excludes (x∘e) feasible.1))

theorem mounted_pin (F : Formula n) (e : Fin 6→Fin n)
    (rows : ∀c∈ClausePairBlindPin.pin,∃d∈F,(c.relabel e).Perm d) :
    impossible F (e 0) true=true := by
  apply mounted F ClausePairBlindPin.pin e 0 true rows
  · decide +kernel
  · intro z eq; rw [ClausePairBlindPin.pin_eval,eq]; rfl

theorem cover_flag (F : Formula n) : impossible (ClausePairBlindCover.cover F) (ClausePairBlindCover.flag n) true=true := by
  apply mounted_pin _ (ClausePairBlindCover.gadget n)
  intro c mem
  exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨c,mem,rfl⟩),.refl _⟩

private theorem signed_mounted (F : Formula n) (e : Fin 6→Fin n) (value : Bool)
    (rows : ∀c∈ClausePairObservation.signedPin value,∃d∈F,(c.relabel e).Perm d) :
    impossible F (e 0) (!value)=true := by
  apply mounted F _ e 0 (!value) rows
  · cases value <;> decide +kernel
  · intro z eq; rw [ClausePairObservation.signed_eval,eq]; cases value <;> rfl

theorem left_exclusion (yes : Bool) : impossible (ClausePairObservation.formula yes) 0 true=true := by
  apply signed_mounted _ ClausePairObservation.left false
  intro c mem
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨c,mem,rfl⟩)),.refl _⟩

theorem right_exclusion (yes : Bool) : impossible (ClausePairObservation.formula yes) 0 yes=true := by
  have run := signed_mounted (ClausePairObservation.formula yes) ClausePairObservation.right (!yes) (by
    intro c mem
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨c,mem,rfl⟩)),.refl _⟩)
  simpa only [Bool.not_not] using run

theorem refutes_pair (yes : Bool) : refutes (ClausePairObservation.formula yes)=!yes := by
  cases yes with
  | false => exact (refutes_iff _).mpr ⟨0,right_exclusion false,left_exclusion false⟩
  | true =>
    apply Bool.eq_false_iff.mpr
    intro bad
    apply refutes_sound _ bad
    exact ⟨ClausePairObservation.sample,(ClausePairObservation.accepts ..).mpr ⟨rfl,by decide,by decide⟩⟩

set_option maxRecDepth 9000 in
set_option maxHeartbeats 1200000 in
/-- Executing the witness search on the same two public signed files also decides the pair. -/
theorem find_pair (yes : Bool) : (findModel (ClausePairObservation.formula yes)).isSome=yes := by
  cases yes with
  | false =>
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp hit
    exact refutes_sound _ (refutes_pair false) ⟨v.get,find_sound _ v hv⟩
  | true =>
    apply List.findSome?_isSome_iff.mpr
    exact ⟨(1,true),by simp [queries],by decide +kernel⟩

end PhysicalPnp.ClausePairProbe
