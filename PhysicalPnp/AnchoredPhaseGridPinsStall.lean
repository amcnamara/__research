import PhysicalPnp.AnchoredPhaseGridDegree
import PhysicalPnp.AnchoredPhaseGridPins

/-! Adding either polarity of explicit unit pins preserves the failure of
the unrestricted-order *sparse* sweep on the phase grid. In particular,
the two opposed binary files have this property before reading the pins. -/
namespace PhysicalPnp.AnchoredPhaseGrid.Pins

open Std.Sat (CNF)
open GridWitnessOrder (Site)
open ClauseSparseEliminate (occurrences)
open private full from PhysicalPnp.AnchoredPhaseGridDegree

private theorem too_many (core ps ns : CNF α) (hp : 2≤ps.length) (hn : 2≤ns.length) :
    ClauseSparseEliminate.resolve core ps ns=none := by
  rcases ps with _ | ⟨p,ps⟩
  · simp at hp
  rcases ps with _ | ⟨p',ps⟩
  · simp at hp
  rcases ns with _ | ⟨n,ns⟩
  · simp at hn
  rcases ns with _ | ⟨n',ns⟩
  · simp at hn
  rfl

private theorem stalled [DecidableEq α] (F : CNF α) (rows : ∀c∈F,(c.map Prod.fst).Nodup)
    (counts : ∀i b,2≤occurrences F i b) (order : List α) :
    ClauseSparseEliminate.sweep order F=⟨F,[]⟩ := by
  have step (i : α) : ClauseSparseEliminate.step F i=none := by
    have b := ClauseSparseEliminate.bucket_counts F i rows
    simp [ClauseSparseEliminate.step,too_many _ _ _ ((counts i true).trans_eq b.1.symm)
      ((counts i false).trans_eq b.2.symm)]
  induction order with
  | nil=>rfl
  | cons i us ih=>simpa [ClauseSparseEliminate.sweep,step] using ih

private theorem append_counts (m : ℕ) (hm : 2≤m) (head : CNF (Var m)) (i : Var m) (s : Bool) :
    2≤occurrences (head++formula m) i s := by
  have eq : occurrences (head++formula m) i s=occurrences head i s+occurrences (formula m) i s := by
    simp [occurrences,ClauseSparseEliminate.charge]
  rw [eq];have bound:=signed_degree m hm i s;omega

private theorem append_rows (m : ℕ) (head : CNF (Var m)) (clean : ∀c∈head,(c.map Prod.fst).Nodup)
    (c : CNF.Clause (Var m)) (mem : c∈head++formula m) : (c.map Prod.fst).Nodup :=
  (List.mem_append.mp mem).elim (clean c) (fun occurs=>(proper m c occurs).1)

/-- No public pivot can eliminate a column even after prepending arbitrary
constraints which use each variable at most once per row. -/
theorem with_prefix (m : ℕ) (hm : 2≤m) (head : CNF (Var m))
    (clean : ∀c∈head,(c.map Prod.fst).Nodup) (order : List (Var m)) :
    ClauseSparseEliminate.sweep order (head++formula m)=⟨head++formula m,[]⟩ :=
  stalled _ (append_rows m head clean) (append_counts m hm head) order

private def source (a b c d : Site m) := attach a b c d (formula m)

def packed (a b c d : Site m) := SpectralRawFormula.pack ((attach a b c d (formula m)).relabel Fin.val)

theorem packed_unchanged (m : ℕ) (hm : 2≤m) (a b c d : Site m)
    (order : List (Fin (packed a b c d).names.length)) :
    ClauseSparseEliminate.sweep order (packed a b c d).formula=⟨(packed a b c d).formula,[]⟩ := by
  let F := source a b c d
  let U := attach a b c d []
  have eq : F=U++formula m := rfl
  have complete : ClauseOccurrenceQuotient.Full F := by
    intro i;obtain ⟨r,hr,lit⟩:=full m hm i;exact ⟨r,List.mem_append_right U hr,lit⟩
  obtain ⟨e,names,_⟩:=ClauseOccurrenceQuotient.packing_names F complete Fin.valEmbedding
  change F.relabel e=(packed a b c d).formula at names
  rw [←names]
  apply stalled
  · intro row mem;obtain ⟨old,found,rfl⟩:=List.mem_map.mp mem
    have clean : ∀ r∈U,(r.map Prod.fst).Nodup := by
      simp [U,attach]
    have nd := append_rows m U clean old (eq ▸ found)
    have mapped : ((old.map Prod.fst).map e).Nodup := nd.map e.injective
    simpa only [CNF.Clause.relabel,List.map_map,Function.comp_def] using mapped
  · intro j s;obtain ⟨i,rfl⟩:=e.surjective j
    have cnt : 2≤occurrences F i s := eq ▸ append_counts m hm U i s
    exact cnt.trans_eq (ClauseSparseEliminate.renamed_occurrences F e.toEmbedding i s).symm

theorem raw_stalled (m : ℕ) (hm : 2≤m) (a b c d : Site m) :
    (ClauseSparseEliminate.raw (word a b c d)).value=some ⟨packed a b c d,⟨(packed a b c d).formula,[]⟩⟩ := by
  have p : SpectralRawFormula.parse (word a b c d)=some (packed a b c d) := by
    simp [SpectralRawFormula.parse,parsed,packed]
  rw [ClauseSparseEliminate.raw_value,p]
  change some (⟨packed a b c d,ClauseSparseEliminate.prepare (packed a b c d).formula⟩ : ClauseSparseEliminate.Reduced)=_
  rw [ClauseSparseEliminate.prepare,packed_unchanged m hm]

end PhysicalPnp.AnchoredPhaseGrid.Pins
