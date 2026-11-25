import PhysicalPnp.BalancedCoverRawSettings

/-! The exact public address of the negative data port in the last-occurrence
directory. Six distinct port names follow its last appearance. -/

namespace PhysicalPnp.BalancedCoverRaw

open BalancedCoverSource (clauses neg lit)
open LocalReferenceSpin (allOccurrences Acc)
open SharingCircle (Triple)
open WiringSATTriples
open WiringResidue (Wiring)
open private occurrences_length from PhysicalPnp.LocalReferenceSpin
open private labelEquiv from PhysicalPnp.WiringSATTriplesLayout

private theorem retain_tail [DecidableEq V] (xs tail : List V) (distinct : tail.Nodup) :
    ∃ pre, (xs++tail).dedup=pre++tail := by
  induction xs with
  | nil => exact ⟨[],by simpa using distinct.dedup⟩
  | cons v xs ih =>
    obtain ⟨pre,h⟩ := ih
    by_cases seen : v∈xs++tail
    · exact ⟨pre,by simpa only [List.cons_append,List.dedup_cons_of_mem seen] using h⟩
    · exact ⟨v::pre,by rw [List.cons_append,List.dedup_cons_of_not_mem seen,h,List.cons_append]⟩

private theorem index_from_end [DecidableEq V] (pre tail : List V) (v : V)
    (distinct : (v::tail).Nodup) :
    ((pre++v::tail).dedup).idxOf v+tail.length+1=(pre++v::tail).dedup.length := by
  obtain ⟨front,eq⟩ := retain_tail pre (v::tail) distinct
  have nodup := List.nodup_dedup (pre++v::tail)
  rw [eq] at nodup ⊢
  have missing : v∉front := fun h => (List.disjoint_of_nodup_append nodup) h (by simp)
  simp [List.idxOf_append_of_not_mem missing,add_assoc]

private theorem site_tail (k : ℕ) : ∃ pre tail : List (Site (clauses k)),
    (compile (clauses k)).flatMap Triple.sites=pre++neg k::tail ∧ tail.length=6 ∧
    (neg k::tail).Nodup := by
  let F := clauses k
  have nonempty : allOccurrences F≠[] := by
    intro empty
    have size := occurrences_length F
    rw [empty,literals] at size
    simp at size
  obtain ⟨pre,g,last⟩ : ∃ pre g,allOccurrences F=pre++[g] :=
    ⟨_,_,(List.dropLast_append_getLast nonempty).symm⟩
  obtain ⟨front,rows⟩ : ∃ front : Wiring (Site F),compile F=front++gate F g := by
    unfold compile
    rw [last,List.flatMap_append,List.flatMap_singleton]
    exact ⟨_,(List.append_assoc _ _ _).symm⟩
  let tail := [aux F g 0,stage F (before g) true,stage F (after_ g) false,
    aux F g 1,stage F (before g) false,aux F g 2]
  refine ⟨front.flatMap Triple.sites ++ [aux F g 0,aux F g 1],tail,?_,rfl,?_⟩
  · change (compile F).flatMap Triple.sites=_
    rw [rows,List.flatMap_append]
    simp [tail,gate,F,lit,neg,Triple.sites,List.append_assoc]
  · have ne : after_ g ≠ before g := by
      intro h
      have vals := congrArg (fun a : Acc F => a.2.val) h
      change g.2.val+1=g.2.val at vals
      omega
    simp [tail,neg,aux,stage,data,ne]

private theorem from_directory [DecidableEq V] (W : Wiring V) (used : ∀v,v∈directory W)
    (v : V) (pre tail : List V) (trace : W.flatMap Triple.sites=pre++v::tail)
    (distinct : (v::tail).Nodup) :
    (labelEquiv W used v).val + tail.length+1=(directory W).length := by
  change (W.flatMap Triple.sites).dedup.idxOf v+tail.length+1=(W.flatMap Triple.sites).dedup.length
  rw [trace]
  exact index_from_end pre tail v distinct

theorem raw_neg_value (k : ℕ) : raw_neg k=12*k+11 := by
  obtain ⟨pre,tail,trace,length,distinct⟩ := site_tail k
  have index := from_directory (compile (clauses k)) (listed (clauses k)) (neg k) pre tail trace distinct
  change raw_neg k+tail.length+1=(directory (compile (clauses k))).length at index
  rw [length,directory_length,literals] at index
  simp only [clauses,List.length_replicate] at index
  omega

end PhysicalPnp.BalancedCoverRaw
