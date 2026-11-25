import PhysicalPnp.BalancedCoverRaw
import Mathlib.Data.List.Count

/-! Exact multiplicity of the negative data port in the dense, numeric board.
Each source occurrence contributes its port to the first equation of its gate. -/

namespace PhysicalPnp.BalancedCoverRaw

open BalancedCoverSource (clauses neg lit)
open LocalReferenceSpin (allOccurrences)
open SharingCircle (Triple)
open WiringSATTriples
open WiringResidue (Wiring hits move)
open private occurrences_length from PhysicalPnp.LocalReferenceSpin

private theorem hits_append [DecidableEq V] (xs ys : Wiring V) (v : V) :
    hits (xs++ys) v = hits xs v + hits ys v := by simp [hits,List.flatMap_append,List.count_append]

private theorem hits_rows [DecidableEq V] (xs : List I) (f : I → Triple V) (v : V)
    (h : ℕ) (each : ∀ i, hits [f i] v=h) : hits (xs.map f) v=xs.length*h := by
  have single (i : I) : (f i).sites.count v=h := by simpa [hits] using each i
  induction xs with
  | nil => simp [hits]
  | cons a xs ih =>
    change ((f a).sites++(xs.map f).flatMap Triple.sites).count v=_
    rw [List.count_append,single,show ((xs.map f).flatMap Triple.sites).count v=xs.length*h from ih]
    simp [Nat.succ_mul,add_comm]

private theorem hits_blocks [DecidableEq V] (xs : List I) (f : I → Wiring V) (v : V) (h : ℕ)
    (each : ∀ i,hits (f i) v=h) : hits (xs.flatMap f) v=xs.length*h := by
  induction xs with
  | nil => simp [hits]
  | cons a xs ih => simp [hits_append,each,ih,Nat.succ_mul,add_comm]

theorem source_neg_count (k : ℕ) :
    hits (compile (clauses k)) (neg k)=2*(k+1)+1 := by
  let F := clauses k
  let v := neg k
  have ha : hits (anchors F) v=0 := by
    simp [F,v,neg,hits,anchors,Triple.sites,fixed,data,List.count_cons]
  have hd (i : Fin 1) : hits [dataPair F i] v=1 := by
    have hz : i=0 := Subsingleton.elim _ _
    simp [hz,F,v,neg,hits,dataPair,Triple.sites,data,fixed,List.count_cons]
  have hs (a : LocalReferenceSpin.Acc F) : hits [stagePair F a] v=0 := by
    simp [F,v,neg,hits,stagePair,Triple.sites,data,stage,fixed,List.count_cons]
  have hp (c : Fin F.length) : hits (pins F c) v=0 := by
    simp [F,v,neg,hits,pins,Triple.sites,data,stage,fixed,List.count_cons]
  have hg (g : LocalReferenceSpin.Occ F) : hits (gate F g) v=1 := by
    simp [F,v,neg,hits,gate,lit,Triple.sites,data,aux,stage,List.count_cons]
  change hits (compile F) v=_
  rw [compile,hits_append,hits_append,hits_append,hits_append,ha,hits_rows _ _ _ _ hd,
    hits_rows _ _ _ _ hs,hits_blocks _ _ _ _ hp,hits_blocks _ _ _ _ hg,
    List.length_finRange,occurrences_length,literals]
  omega

private theorem mapped_sites (F : Wiring α) (f : α → β) :
    ((F.map (move f)).flatMap Triple.sites)=(F.flatMap Triple.sites).map f := by
  rw [List.map_flatMap,List.flatMap_map]
  rfl

/-- The data complementary-pair row contains one additional occurrence beyond
the two literal gates for each clause. The count keeps all list multiplicities. -/
theorem neg_count (k : ℕ) :
    ((board (raw k)).flatMap Triple.sites).count (raw_neg k)=2*(k+1)+1 := by
  rw [raw_board,mapped_sites,raw_neg,List.count_map_of_injective _ _ (label_injective k)]
  exact source_neg_count k

end PhysicalPnp.BalancedCoverRaw
