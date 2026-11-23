import PhysicalPnp.ClauseAffineFixedPoint
import PhysicalPnp.ClauseLocalBlocks

/-! A single disjunction with two distinct names has a full affine hull.
If every clause has its own scope, the original-file grouping algorithm
therefore passes the entire Boolean space to every projection round. -/

namespace PhysicalPnp.ClauseAffineScopeLimit

open ClauseLocalAffine (Bits Block Hull xor3 hull_of_mem hull_closed)
open ClauseLocalBlocks (scope fiber groups build)
open LocalReferenceSpin (Formula)
open Std.Sat (CNF)

private theorem fiber_read (F : Formula n) (distinct : (F.map scope).Nodup)
    (c : CNF.Clause (Fin n)) (mem : c∈F) (x : Bits n) :
    (fiber F (scope c)).eval x=c.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [fiber,CNF.eval,List.all_eq_true,List.mem_filter,decide_eq_true_eq]
  constructor
  · exact fun all=>all c ⟨mem,rfl⟩
  · rintro hit d ⟨hd,same⟩
    exact (List.inj_on_of_nodup_map distinct hd mem same).symm ▸ hit

private theorem splice (c : CNF.Clause (Fin n)) (names : (c.map Prod.fst).Nodup)
    (size : 2≤c.length) (x : Bits n) :
    ∃u v w : Bits n,c.eval u=true ∧ c.eval v=true ∧ c.eval w=true ∧ xor3 u v w=x := by
  obtain ⟨l,k,t,rfl⟩ : ∃l k t,c=l::k::t := by
    cases c with
    | nil => simp at size
    | cons l cs =>
      cases cs with
      | nil => simp at size
      | cons k t => exact ⟨l,k,t,rfl⟩
  obtain ⟨i,p⟩ := l
  obtain ⟨j,q⟩ := k
  have ne : i≠j := fun h=>(List.nodup_cons.mp names).1 (by simp [h])
  let u := Function.update x i p
  let v := Function.update x j q
  let w := Function.update u j q
  refine ⟨u,v,w,?_,?_,?_,?_⟩
  · simp [CNF.Clause.eval,u]
  · simp [CNF.Clause.eval,v]
  · simp [CNF.Clause.eval,w]
  · funext a
    by_cases hi : a=i <;> by_cases hj : a=j <;> simp_all [xor3,u,v,w,Function.update_apply]
    cases p <;> cases x i <;> rfl

theorem unrestricted (F : Formula n) (distinct : (F.map scope).Nodup)
    (proper : ∀c∈F,(c.map Prod.fst).Nodup ∧ 2≤c.length) :
    ClauseAffineFixedPoint.Unrestricted (groups F) := by
  intro x
  apply (ClauseLocalAffine.system_iff _ x).mpr
  intro B mem
  obtain ⟨s,key,small,rfl⟩ := (ClauseLocalBlocks.group_mem F B).mp mem
  obtain ⟨c,hc,rfl⟩ := (ClauseLocalBlocks.key_mem F s).mp key
  let A := build (scope c) small (fiber F (scope c))
  have from_clause (v : Bits n) (good : c.eval v=true) : Hull A.table.get (A.localWord v) :=
    hull_of_mem _ _ ((ClauseLocalBlocks.build_read F _ small v).trans ((fiber_read F distinct c hc v).trans good))
  obtain ⟨u,v,w,hu,hv,hw,equal⟩ := splice c (proper c hc).1 (proper c hc).2 x
  rw [←equal]
  exact hull_closed _ _ _ _ (from_clause u hu) (from_clause v hv) (from_clause w hw)

theorem every_round (F : Formula n) (distinct : (F.map scope).Nodup)
    (proper : ∀c∈F,(c.map Prod.fst).Nodup ∧ 2≤c.length) (k : ℕ) :
    (ClauseAffineFilter.refineBlocks^[k]) (groups F)=groups F :=
  ClauseAffineFixedPoint.every_round _ (unrestricted F distinct proper) k

end PhysicalPnp.ClauseAffineScopeLimit
