import PhysicalPnp.FixedSearchDotPath

/-! On the actual greedy path the last leading unit has the numerical
name zero. The number of preceding units is the queried numerical site.
Both facts follow from the descending order of the written prefix. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open DotWitness (width witness)

theorem query_prefix (g : ℕ) (a b : Bits n) (i : Fin (width n)) :
    ∃(ps : CNF (Fin (width n))) (last : Bool),
      DotPath.query g a b i=HistoryCNF.serialize (ps++([(0,last)]::DotSpacer.formula g a b)) ∧
      ps.length=i.val ∧ ∀c∈ps, ∃(j : Fin (width n)) (s : Bool), j.val≠0 ∧ c=[(j,s)] := by
  cases hi : i.val with
  | zero =>
    have same : i=0 := Fin.ext (by simpa using hi)
    subst i
    exact ⟨[],false,rfl,rfl,by simp⟩
  | succ k =>
    let ns := ((List.finRange (n+n)).map Fin.succ).take k
    have names : (List.finRange (width n)).take i.val=0::ns := by
      rw [hi,List.finRange_succ]
      rfl
    let ps := [(i,false)]::ns.reverse.map (fun j=>[(j,witness a b j)])
    refine ⟨ps,witness a b 0,?_,?_,?_⟩
    · simp [DotPath.query,DotPath.prior,pin,ps,names,List.append_assoc]
    · have bound : k≤n+n := by have h:=i.isLt; change i.val<n+n+1 at h; omega
      simp [ps,ns,hi,Nat.min_eq_left bound]
    · intro c hc
      rcases List.mem_cons.mp hc with rfl|more
      · exact ⟨i,false,by omega,rfl⟩
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp more
        have inc := List.mem_of_mem_take (List.mem_reverse.mp hj : j∈ns)
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp inc
        exact ⟨l.succ,_,by simp,rfl⟩

end PhysicalPnp.FixedSearch.DotGreedyReader
