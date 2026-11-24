import PhysicalPnp.ClauseTwoTerminalConflict

/-! The two rails used to branch occur on the same vertex-simple path
returned by the public predecessor search. Physical rail indices distinguish
parallel edges even when their two endpoint addresses are identical. -/
namespace PhysicalPnp.ClauseTwoTerminal.Conflict

open SignedCutFlow

private def Simple (G : Digraph n m) (f : Flow m) (s : Fin n) (D : Table n m) : Prop :=
  ∀v ids, read D v=some ids → (ids.map (residualHead G f) ++ [s]).Nodup

private theorem simple_initial (G : Digraph n m) (f : Flow m) (s : Fin n) : Simple G f s (initialTable s m) := by
  intro v p h
  by_cases same:v=s
  · simp [initialTable,same] at h
    simp [h]
  · simp [initialTable,same] at h

private theorem simple_grow (G : Digraph n m) (f : Flow m) (s : Fin n) (D : Table n m)
    (ok : Sound G f s D) (simple : Simple G f s D) (hit : (scan G f D).1=some e) : Simple G f s (grow G f D e) := by
  obtain ⟨old,new⟩:=scan_hit hit
  obtain ⟨p,mem⟩:=Option.isSome_iff_exists.mp old
  intro v ids hv
  unfold grow at hv
  rw [mem,Option.getD_some,read_put] at hv
  by_cases eq:v=residualHead G f e
  · rw [if_pos eq] at hv
    cases Option.some.inj hv
    refine List.nodup_cons.mpr ⟨?_,simple _ p mem⟩
    intro clash
    rcases List.mem_append.mp clash with seenBefore|atSource
    · obtain ⟨j,hj,addr⟩:=List.mem_map.mp seenBefore
      have reached := (ok.record _ _ mem).2 j hj
      rw [addr,new] at reached
      contradiction
    · have atRoot : residualHead G f e=s := List.mem_singleton.mp atSource
      rw [atRoot,ok.root] at new
      contradiction
  · rw [if_neg eq] at hv
    exact simple _ _ hv

private theorem simple_search (G : Digraph n m) (f : Flow m) (s : Fin n) : Simple G f s (search G f s).table := by
  have all (fuel : ℕ) (D : Table n m) (ok : Sound G f s D) (simple : Simple G f s D) :
      Simple G f s (explore G f fuel D).table := by
    induction fuel generalizing D with
    | zero => exact simple
    | succ k ih =>
      cases hit:(scan G f D).1 with
      | none => simpa only [explore,hit] using simple
      | some e => simpa only [explore,hit] using ih _ (sound_grow ok hit) (simple_grow G f s D ok simple hit)
  exact all _ _ (sound_initial ..) (simple_initial G f s)

theorem occurs (P : Public) (ls : List (Link P)) (ids : List (Fin ls.length)) (u : Rail P)
    (selected : u∈pathMask P ls ids) : ∃e∈ids,(ls.get e).port=u := by
  induction ids with
  | nil => simp [pathMask] at selected
  | cons i is ih =>
    rcases Finset.mem_symmDiff.mp selected with h|h
    · exact ⟨i,List.mem_cons_self, (Finset.mem_singleton.mp h.1).symm⟩
    · obtain ⟨e,mem,same⟩:=ih h.1
      exact ⟨e,List.mem_cons_of_mem _ mem,same⟩

theorem conflict_path (P : Public) (a : Mask P) (j : Fin P.switches.length)
    (hit : (inspect P a).value=.conflict j) :
    let ls:=records P a
    let G:=graph P ls
    ∃ids, ResidualPath G (empty _) P.source P.sink ids ∧
      (ids.map (fun i=>(ls.get i).dst) ++ [P.source]).Nodup ∧
      (∃e∈ids,(ls.get e).port=(j,false)) ∧ (∃e∈ids,(ls.get e).port=(j,true)) := by
  obtain ⟨u,found,_,_,left,right⟩:=inspect_conflict P a j hit
  obtain ⟨ids,saved,rfl⟩:=Option.map_eq_some_iff.mp found
  let ls:=records P a
  let G:=graph P ls
  have nodup:=simple_search G (empty _) P.source P.sink ids saved
  refine ⟨ids,((search_spec G (empty _) P.source).1.record _ _ saved).1,?_,occurs _ _ _ _ left,occurs _ _ _ _ right⟩
  have heads : residualHead G (empty _)=(fun i=>(ls.get i).dst) := by
    funext i
    simp [G,residualHead,empty,SignedCutFlow.read]
  rwa [heads] at nodup

end PhysicalPnp.ClauseTwoTerminal.Conflict
