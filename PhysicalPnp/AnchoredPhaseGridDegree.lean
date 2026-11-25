import PhysicalPnp.AnchoredPhaseGrid
import PhysicalPnp.ClauseOccurrenceQuotientPacking
import PhysicalPnp.ClauseSparseEliminatePadding
import PhysicalPnp.ClauseSparseEliminateRaw

/-! Horizontal and vertical edge lists each contribute a clause of either
sign to every grid site, including corners. The original phase column
occurs in both groups. The sparse sweep finds no eligible pivot. -/
namespace PhysicalPnp.AnchoredPhaseGrid

open Std.Sat (CNF)
open GridWitnessOrder (Site number horizontal flipEdge)
open ClauseSparseEliminate (occurrences)

private theorem horizontal_touches (k : ℕ) (hk : 1≤k) (p : Site (k+1)) :
    ∃ e∈horizontal k, p=e.1 ∨ p=e.2 := by
  by_cases inside : p.2.val+1<k+1
  · let q : Site (k+1) := (p.1,⟨p.2.val+1,inside⟩)
    exact ⟨(p,q),(GridWitnessOrder.horizontal_mem p q).mpr ⟨rfl,rfl⟩,.inl rfl⟩
  · let q : Site (k+1) := (p.1,⟨p.2.val-1,by have cap:=p.2.isLt;omega⟩)
    refine ⟨(q,p),(GridWitnessOrder.horizontal_mem q p).mpr ⟨rfl,?_⟩,.inr rfl⟩
    change p.2.val-1+1=p.2.val;omega

private theorem vertical_touches (k : ℕ) (hk : 1≤k) (p : Site (k+1)) :
    ∃ e∈(horizontal k).map flipEdge, p=e.1 ∨ p=e.2 := by
  obtain ⟨e,he,hit⟩:=horizontal_touches k hk p.swap
  refine ⟨flipEdge e,List.mem_map_of_mem he,?_⟩
  rcases hit with fst | snd
  · exact .inl (by simpa [flipEdge] using congrArg Prod.swap fst)
  · exact .inr (by simpa [flipEdge] using congrArg Prod.swap snd)

private theorem side_degree (es : List (Site m × Site m)) (p : Site m)
    (touches : ∃e∈es,p=e.1 ∨ p=e.2) (i : Var m) (port : i=phase m ∨ i=site p) (b : Bool) :
    1≤occurrences (blocks es) i b := by
  apply le_trans _ (ClauseSparseEliminate.rowCount_le (blocks es) i b)
  apply List.countP_pos_iff.mpr
  obtain ⟨e,he,hit⟩:=touches
  refine ⟨row e b,row_mem e es he b,List.contains_iff_mem.mpr ?_⟩
  rcases port with rfl | rfl
  · simp [row]
  · rcases hit with rfl | rfl <;> simp [row]

private theorem portions (a b : List (Site m × Site m)) (i : Var m) (s : Bool) :
    occurrences (blocks (a++b)) i s=occurrences (blocks a) i s+occurrences (blocks b) i s := by
  simp [blocks,occurrences,ClauseSparseEliminate.charge]

theorem signed_degree (m : ℕ) (hm : 2≤m) (i : Var m) (s : Bool) :
    2 ≤ occurrences (formula m) i s := by
  cases m with
  | zero=>omega
  | succ k=>
    have hk : 1≤k := by omega
    have covers (p : Site (k+1)) (h : i=phase (k+1) ∨ i=site p) : 2≤occurrences (formula (k+1)) i s := by
      have x:=side_degree _ p (horizontal_touches k hk p) i h s
      have y:=side_degree _ p (vertical_touches k hk p) i h s
      rw [formula,GridWitnessOrder.edges,portions];omega
    rcases Fin.eq_zero_or_eq_succ i with zero | ⟨j,mem⟩
    · exact covers (0,0) (.inl zero)
    · exact covers ((number (k+1)).symm j) (.inr (by simpa [site] using mem))

theorem unchanged (m : ℕ) (hm : 2≤m) (order : List (Var m)) :
    ClauseSparseEliminate.sweep order (formula m)=⟨formula m,[]⟩ :=
  ClauseSparseEliminate.sweep_unchanged _ (proper m) (signed_degree m hm) order

private theorem full (m : ℕ) (hm : 2≤m) : ClauseOccurrenceQuotient.Full (formula m) := by
  intro i
  have bins:= (ClauseSparseEliminate.bucket_counts (formula m) i (fun c hc=>(proper m c hc).1)).1
  have count:= (ClauseSparseEliminate.bin_counts (formula m) i).1
  have deg:=signed_degree m hm i true
  have has : 0<ClauseSparseEliminate.rowCount (formula m) i true := by omega
  obtain ⟨c,mc,lit⟩:=List.countP_pos_iff.mp has
  exact ⟨c,mc,List.mem_map.mpr ⟨(i,true),List.contains_iff_mem.mp lit,rfl⟩⟩

private theorem proper_transport (F : CNF α) (f : α ↪ β) (ok : ClauseLinearProbe.Proper F) :
    ClauseLinearProbe.Proper (F.relabel f) := by
  intro c hc;obtain ⟨old,mem,rfl⟩:=List.mem_map.mp hc
  obtain ⟨nd,len⟩:=ok old mem
  constructor
  · simpa [ClauseLinearProbe.names,CNF.Clause.relabel,List.map_map,Function.comp_def] using nd.map f.injective
  · simpa [CNF.Clause.relabel] using len

def packed (m : ℕ) := SpectralRawFormula.pack ((formula m).relabel Fin.val)

theorem packed_sweep (m : ℕ) (hm : 2≤m) (order : List (Fin (packed m).names.length)) :
    ClauseSparseEliminate.sweep order (packed m).formula=⟨(packed m).formula,[]⟩ := by
  obtain ⟨d,rename,_⟩:=ClauseOccurrenceQuotient.packing_names (formula m) (full m hm) Fin.valEmbedding
  change (formula m).relabel d=(packed m).formula at rename
  rw [←rename]
  apply ClauseSparseEliminate.sweep_unchanged
  · exact proper_transport _ d.toEmbedding (proper m)
  · intro j s
    obtain ⟨i,rfl⟩:=d.surjective j
    exact (signed_degree m hm i s).trans_eq (ClauseSparseEliminate.renamed_occurrences (formula m) d.toEmbedding i s).symm

theorem raw_stalled (m : ℕ) (hm : 2≤m) : (ClauseSparseEliminate.raw (file m)).value=
    some ⟨packed m,⟨(packed m).formula,[]⟩⟩ := by
  have p : SpectralRawFormula.parse (file m)=some (packed m) := by
    simp [SpectralRawFormula.parse,file,HistoryCNF.parse_serialize,packed]
  rw [ClauseSparseEliminate.raw_value,p]
  change some (⟨packed m,ClauseSparseEliminate.prepare (packed m).formula⟩ : ClauseSparseEliminate.Reduced)=_
  rw [ClauseSparseEliminate.prepare,packed_sweep m hm]

end PhysicalPnp.AnchoredPhaseGrid
