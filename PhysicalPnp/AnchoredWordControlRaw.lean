import PhysicalPnp.AnchoredWordControlShape
import PhysicalPnp.AnchoredWordCNFRaw
import PhysicalPnp.AnchoredWordReach
import PhysicalPnp.FixedSearchPadded

/-! The last full prefix lists every original name in numeric order. The
default raw loader therefore recognizes the intervals without a supplied
ordering, on the original binary words. -/
namespace PhysicalPnp.AnchoredWordControl

open Std.Sat (CNF)
open FixedSearch
open private row_coordinate from PhysicalPnp.FixedSearchPadded

private theorem directory (pre : CNF (Fin d)) (s : Bits d) :
    SpectralRawFormula.names ((pre++[wordClause d s]).relabel Fin.val)=List.range d := by
  have small : SpectralRawFormula.occurrences (pre.relabel Fin.val) ⊆ List.range d := by
    intro j seen
    obtain ⟨c,hc,hit⟩ := List.mem_flatMap.mp seen
    obtain ⟨c',_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hit
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
    exact List.mem_range.mpr v.1.isLt
  have full : (List.finRange d).take d=List.finRange d := List.take_of_length_le (by simp)
  have split : SpectralRawFormula.occurrences ((pre++[wordClause d s]).relabel Fin.val)=
      SpectralRawFormula.occurrences (pre.relabel Fin.val) ++ List.range d := by
    simp [SpectralRawFormula.occurrences,CNF.relabel,CNF.Clause.relabel,wordClause,full,
      List.map_map,Function.comp_def]
  rw [SpectralRawFormula.names,split,List.Subset.dedup_append_right small,List.nodup_range.dedup]

def prepared (t : Bits (n+3)) (live : Bool) : SpectralRawFormula.Packed :=
  ⟨List.range (n+3),Padded.dense (formula t live)⟩

theorem parsed (t : Bits (n+3)) (live : Bool) : SpectralRawFormula.parse (file t live)=some (prepared t live) := by
  let front : List (Row n) := List.ofFn (.exit false) ++ List.ofFn (.exit true) ++ [.terminal true]
  have split : formula t live=front.map (row t live) ++ [wordClause (n+3) (spelling t live (.terminal false))] := by
    simp [formula,tags,front,List.append_assoc,row,width]
  rw [file,SpectralRawFormula.parse,HistoryCNF.parse_serialize]
  apply congrArg some
  unfold SpectralRawFormula.pack
  dsimp only
  rw [show SpectralRawFormula.names ((formula t live).relabel Fin.val)=List.range (n+3) by rw [split]; apply directory]
  apply congrArg (SpectralRawFormula.Packed.mk _)
  simp [Padded.dense,CNF.relabel,List.map_map,Function.comp_def,row_coordinate]

private theorem coordinate_member (c : CNF.Clause (Fin d)) (i : Fin d) :
    (∃s,(Padded.coordinate i,s)∈c.relabel Padded.coordinate) ↔ ∃s,(i,s)∈c := by
  constructor
  · rintro ⟨s,mem⟩
    obtain ⟨⟨j,b⟩,old,eq⟩ := List.mem_map.mp mem
    have same : j=i := Fin.ext (congrArg (fun v : Fin (List.range d).length => v.val) (Prod.mk.inj eq).1)
    exact ⟨b,same ▸ old⟩
  · rintro ⟨s,mem⟩
    exact ⟨s,List.mem_map.mpr ⟨(i,s),mem,rfl⟩⟩

theorem covered_default (t : Bits (n+3)) (live : Bool) :
    AnchoredWordCNF.Covered 0 1 (prepared t live).formula := by
  intro c hc
  obtain ⟨orig,mem,rfl⟩ := List.mem_map.mp hc
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  apply AnchoredWordCNF.interval_cover _ 0 (width r) (by simpa [prepared] using (width_bounds r).2)
  intro j
  let i : Fin (n+3) := ⟨j.val,by simpa [prepared] using j.isLt⟩
  have eq : j=Padded.coordinate i := Fin.ext rfl
  rw [eq]
  have localScope := (coordinate_member (row t live r) i).trans (scope_iff t live r i)
  simpa using localScope

/-- The certified suffix-state search accepts exactly the live member under
the original file's default dense-name order, with zero missing positions. -/
theorem default_search (t : Bits (n+3)) (live : Bool) :
    ∃rules,AnchoredWordCNF.load 0 (file t live)=some ⟨n+3,rules⟩ ∧
      (!(AnchoredWord.reachable rules (n+3)).isEmpty)=live := by
  obtain ⟨rs,ok⟩ := AnchoredWordCNF.load_of_parse 0 (file t live) (prepared t live) (parsed t live) (covered_default t live)
  have loaded : AnchoredWordCNF.load 0 (file t live)=some ⟨n+3,rs⟩ := by simpa only [prepared,List.length_range] using ok
  refine ⟨rs,loaded,Bool.eq_iff_iff.mpr ?_⟩
  simpa only [Bool.not_eq_true'] using (AnchoredWord.decision rs (n+3)).trans
    ((AnchoredWordCNF.raw_iff 0 (file t live) _ rs loaded).symm.trans (raw_iff t live))

private theorem records_le (F : CNF α) (bound : ∀c∈F,c.length≤d) : LocalCNF.records F≤F.length*(d+1) := by
  induction F with
  | nil => simp [LocalCNF.records]
  | cons c F ih =>
    have a := bound c (by simp)
    have b := ih fun c mem => bound c (by simp [mem])
    change 1+c.length+LocalCNF.records F≤(F.length+1)*(d+1)
    rw [Nat.add_mul]; omega

theorem records_bound (t : Bits (n+3)) (live : Bool) : LocalCNF.records (formula t live)≤2*(n+3)*(n+4) := by
  rw [←count t live]
  apply records_le
  intro c mem
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
  exact (row_length ..).trans_le (width_bounds r).2

theorem raw_length_bound (t : Bits (n+3)) (live : Bool) :
    (file t live).length≤1+(2*(n+3).size+3)*(2*(n+3)*(n+4)) :=
  (HistoryCNF.serialize_length (formula t live)).trans (by gcongr; exact records_bound t live)

end PhysicalPnp.AnchoredWordControl
