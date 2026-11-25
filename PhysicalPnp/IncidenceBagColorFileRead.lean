import PhysicalPnp.IncidenceBagColorFileReadShape
import PhysicalPnp.IncidenceBagColorFiles
import PhysicalPnp.ClauseLocalBlocksParse
import PhysicalPnp.IncidenceBagWorkRows

/-! Recover the complete demand mask from the canonical two-color files and
decide the paired odd cycles from a single ordinary binary word. Off-promise
well-formed formulas receive the same syntactic scan. Correctness of that
verdict is asserted only for the explicitly specified family. -/
namespace PhysicalPnp.IncidenceBag.Color.FileRead

open Std.Sat
open Work (Job)

def signTag : List Bool→Option Bool
  | true::true::tail=>some tail.isEmpty
  | _=>none

/-- A constant number of clause-cell inspections. Numeric name equality
is never queried by the demand extractor. -/
def tag : CNF.Clause ℕ→Option Bool
  | (_,true)::(_,true)::tail=>some tail.isEmpty
  | _=>none

private theorem tag_signs (c : CNF.Clause ℕ) : tag c=signTag (signs c) := by
  rcases c with _|⟨⟨i,b⟩,c⟩
  · rfl
  rcases c with _|⟨⟨j,d⟩,c⟩
  · cases b <;> rfl
  · cases b <;> cases d <;> cases c <;> rfl

def collect : CNF ℕ→Word→Job Word
  | [],acc=>⟨acc,1⟩
  | c::cs,acc=>
    let next:=match tag c with | none=>acc | some b=>b::acc
    let more:=collect cs next
    ⟨more.value,more.work+8⟩

theorem collect_value (F : CNF ℕ) (acc : Word) :
    (collect F acc).value=((signedRows F).filterMap signTag).reverse++acc := by
  induction F generalizing acc with
  | nil=>rfl
  | cons c F ih=>
    cases hit:signTag (signs c) <;> simp [collect,tag_signs,hit,signedRows,List.append_assoc,ih]

theorem collect_work (F : CNF ℕ) (acc : Word) : (collect F acc).work=8*F.length+1 := by
  induction F generalizing acc with
  | nil=>rfl
  | cons c F ih=>simp [collect,ih,Nat.mul_succ]

private theorem collect_size (F : CNF ℕ) :
    (collect F []).value.length≤F.length := by
  rw [collect_value,List.append_nil,List.length_reverse]
  exact (List.length_filterMap_le ..).trans (by simp [signedRows])

def demand (x : Word) : Job (Option Word) :=
  let raw:=ClauseLocalBlocks.parseNames x
  let n:=x.length
  let setup:=raw.work*(n+1)+n+2
  match raw.value with
  | none=>⟨none,setup⟩
  | some F=>let bits:=collect F []; ⟨some bits.value,setup+bits.work⟩

private def spelling (b : Bool) : List Bool := if b then [true,true] else [true,true,false,true]

private theorem marks_spelling (xs : Word) : (xs.map spelling).filterMap signTag=xs := by
  induction xs with
  | nil=>rfl
  | cons b bs ih=>cases b <;> simp [signTag,spelling,ih]

private theorem ignore_edges (m : ℕ) : (List.replicate m [false,false]).filterMap signTag=[] := by
  induction m with | zero=>rfl | succ m ih=>exact ih

/-- Every demand is recovered in the public vertex order, for every graph,
without an input graph, graph size, coloring, or chart supplied to the scan. -/
theorem demand_file (es : Edges n) (f : Bits n) :
    (demand (file es 2 f)).value=some (List.ofFn f) := by
  simp only [demand,ClauseLocalBlocks.parseNames_value,file,Examples.parsed_word,collect_value,List.append_nil,
    signs_relabel,completed,two_shapes,List.filterMap_append,ignore_edges]
  have code : List.ofFn (fun j=>if f j then [true,true] else [true,true,false,true])=(List.ofFn f).map spelling := by
    rw [List.map_ofFn]; rfl
  rw [code,List.filterMap_reverse,marks_spelling,List.reverse_reverse]

theorem malformed (x : Word) (bad : HistoryCNF.parse x=none) : (demand x).value=none := by
  simp [demand,ClauseLocalBlocks.parseNames_value,bad]

private theorem parsed_length (x : Word) (F : CNF ℕ) (hit : HistoryCNF.parse x=some F) : F.length≤x.length := by
  have b:=(SpectralRawFormula.parameter_bounds x (SpectralRawFormula.pack F) (by simp [SpectralRawFormula.parse,hit])).2.1
  simpa [SpectralRawFormula.pack] using b

theorem demand_work (x : Word) : (demand x).work≤18*(x.length+1)^4+10*(x.length+1) := by
  have p:=Nat.mul_le_mul_right (x.length+1) (ClauseLocalBlocks.parseNames_work x)
  rw [show 18*(x.length+1)^3*(x.length+1)=18*(x.length+1)^4 by ring] at p
  cases h:HistoryCNF.parse x with
  | none=>simp only [demand,ClauseLocalBlocks.parseNames_value,h]; omega
  | some F=>have b:=parsed_length x F h; simp only [demand,ClauseLocalBlocks.parseNames_value,h,collect_work]; omega

private def holeAt (a : Array Bool) (i : ℕ) : Bool :=
  !((a[2*i]?.getD true) || (a[2*i+1]?.getD true))

private def inspect (a : Array Bool) : ℕ→Job Bool
  | 0=>⟨false,1⟩
  | i+1=>if holeAt a i then ⟨true,9⟩ else let z:=inspect a i; ⟨z.value,z.work+9⟩

private theorem inspect_iff (a : Array Bool) (n : ℕ) :
    (inspect a n).value=true ↔ ∃ i<n,holeAt a i=true := by
  induction n with
  | zero=>simp [inspect]
  | succ n ih=>
    by_cases last:holeAt a n=true
    · exact ⟨fun _=>⟨n,Nat.lt_succ_self _,last⟩,fun _=>by simp [inspect,last]⟩
    · simp only [inspect,last,Bool.false_eq_true,if_false,ih]
      exact ⟨fun ⟨i,h,u⟩=>⟨i,by omega,u⟩,fun ⟨i,h,u⟩=>⟨i,by by_contra! high; exact last ((show i=n by omega) ▸ u),u⟩⟩

private theorem inspect_work (a : Array Bool) (n : ℕ) : (inspect a n).work≤9*n+1 := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [inspect,Nat.mul_succ]; split <;> dsimp <;> omega

def decidePairs (bs : Word) : Job Bool :=
  let a:=bs.toArray
  let p:=inspect a (a.size/2)
  ⟨p.value,p.work+2*bs.length+2⟩

private theorem twinIndex (i : Fin n) (b : Bool) :
    (Twins.site i b).val=2*i.val+(if b then 1 else 0) := by
  cases b <;> simp [Twins.site,Twins.numbering,finProdFinEquiv,finTwoEquiv,Nat.add_comm]

theorem decide_pairs (f : Bits (n*2)) : (decidePairs (List.ofFn f)).value=Twins.scan f := by
  apply Bool.eq_iff_iff.mpr
  simp only [decidePairs,List.size_toArray,List.length_ofFn,Nat.mul_div_cancel _ (by decide :0<2),
    inspect_iff,Twins.scan,List.any_eq_true,List.mem_finRange,true_and]
  have probe (i : Fin n) (b : Bool) : ((List.ofFn f).toArray[2*i.val+(if b then 1 else 0)]?).getD true=f (Twins.site i b) := by
    rw [←twinIndex i b]
    simp [List.getElem_toArray,List.getElem_ofFn,(Twins.site i b).isLt]
  have same (i : Fin n) : holeAt (List.ofFn f).toArray i.val= !(f (Twins.site i false) || f (Twins.site i true)) := by
    have fst:=probe i false
    have snd:=probe i true
    simp only [Bool.false_eq_true,if_false,if_true,Nat.add_zero] at fst snd
    unfold holeAt; rw [fst,snd]
  constructor
  · rintro ⟨i,hi,hit⟩; exact ⟨⟨i,hi⟩,(same ⟨i,hi⟩) ▸ hit⟩
  · rintro ⟨i,hit⟩; exact ⟨i.val,i.isLt,(same i).symm ▸ hit⟩

def read (x : Word) : Job (Option Bool) :=
  let seen:=demand x
  match seen.value with
  | none=>⟨none,seen.work+1⟩
  | some bs=>let pairs:=decidePairs bs; ⟨some pairs.value,seen.work+pairs.work+1⟩

theorem read_file (k : ℕ) (f : Bits (Cycle.size k*2)) :
    let x:=file (Twins.graph k) 2 f
    (read x).value=some (HistoryCNF.binarySATLanguage x) := by
  have verdict : Twins.scan f=HistoryCNF.binarySATLanguage (file (Twins.graph k) 2 f) := by
    apply Bool.eq_iff_iff.mpr
    rw [HistoryCNF.binarySATLanguage_correct]
    exact (Twins.file_scan k f).symm
  dsimp only
  simp only [read,demand_file,decide_pairs,verdict]

theorem read_work (x : Word) : (read x).work≤18*(x.length+1)^4+22*(x.length+1) := by
  have parse:=demand_work x
  cases h:(demand x).value with
  | none=>simp only [read,h]; omega
  | some bs=>
    have small:bs.length≤x.length := by
      cases hit:HistoryCNF.parse x with
      | none=>rw [malformed x hit] at h; contradiction
      | some F=>
        simp only [demand,ClauseLocalBlocks.parseNames_value,hit,Option.some.injEq] at h
        rw [←h]; exact (collect_size F).trans (parsed_length x F hit)
    have scans:=inspect_work bs.toArray (bs.toArray.size/2)
    simp only [List.size_toArray] at scans
    simp only [read,h,decidePairs,List.size_toArray]; omega

end PhysicalPnp.IncidenceBag.Color.FileRead
