import PhysicalPnp.FixedSearchDotSpacerReaderStream
import PhysicalPnp.FixedSearchDotWitnessMeter

/-! The filter removes exactly the middle physical spacer, for every
number of copies, keeping the terminal directory byte for byte.
The resulting witness is verified on the original spacer-bearing file. -/
namespace PhysicalPnp.FixedSearch.DotSpacerReader

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open BinarySATRaw (digitsCode)
open private frame emitLiteral from PhysicalPnp.HistoryCNF
open private row from PhysicalPnp.FixedSearchPositiveFiles
open private clean piece skip skip_marker skip_stop markerTail relay relay_spec from PhysicalPnp.FixedSearchDotSpacerReaderStream

private def headName (sign : Bool) (ds rest : Word) : Word := true::true::sign::(digitsCode ds++rest)

private theorem first_literal (i : Fin d) (s : Bool) (cs : CNF.Clause (Fin d)) (tail : Word) :
    row ((i,s)::cs)++tail=headName s i.val.bits (frame emitLiteral (cs.relabel Fin.val)++tail) := by
  simp [row,headName,digitsCode,CNF.Clause.relabel,frame,emitLiteral,List.append_assoc]

private theorem address_end (ds tail : Word) :
    (clean true (digitsCode ds++false::tail)).1=digitsCode ds++false::(clean false tail).1 := by
  induction ds with
  | nil =>
    change (clean true (false::false::tail)).1=_
    rw [clean]
    rfl
  | cons b bs ih =>
    change (clean true (true::b::(digitsCode bs++false::tail))).1=true::b::_
    rw [clean]
    exact congrArg (fun r=>true::b::r) ih

private theorem address_more (ds tail : Word) :
    (clean true (digitsCode ds++true::tail)).1=digitsCode ds++true::tail := by
  induction ds with
  | nil =>
    change (clean true (false::true::tail)).1=_
    rw [clean]
    exact congrArg Prod.fst (relay_spec _)
  | cons b bs ih =>
    change (clean true (true::b::(digitsCode bs++true::tail))).1=true::b::_
    rw [clean]
    exact congrArg (fun r=>true::b::r) ih

private theorem data_digits (j : Fin n) : (DotWitness.data j).val.bits≠[] := by
  intro empty
  have size := Nat.size_eq_bits_len (DotWitness.data j).val
  have positive : 0<(DotWitness.data j).val.size := Nat.size_pos.mpr (by dsimp [DotWitness.data]; omega)
  rw [empty] at size
  simp_all

private theorem unit (j : Fin n) (s : Bool) (rest : Word) :
    (clean false (row [(DotWitness.data j,s)]++rest)).1=row [(DotWitness.data j,s)]++(clean false rest).1 := by
  rw [first_literal,first_literal]
  obtain ⟨v,ds,shape⟩ := List.exists_cons_of_ne_nil (data_digits j)
  rw [shape]
  change (clean false (true::true::s::true::v::(digitsCode ds++false::rest))).1=true::true::s::true::v::_
  rw [clean]
  exact congrArg (fun tail=>true::true::s::true::v::tail) (address_end ds rest)

private theorem before (a : Bits n) (js : List (Fin n)) (tail : Word) :
    let left := Positive.bytes (js.map (fun j=>[(DotWitness.data j,a j)]))
    (clean false (left++tail)).1=left++(clean false tail).1 := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    dsimp only
    simp only [List.map_cons,Positive.bytes,List.flatMap_cons,List.append_assoc,unit]
    exact congrArg (row [(DotWitness.data j,a j)]++·) ih

private theorem after (b : Bits n) :
    (clean false (DotWitness.suffix b)).1=DotWitness.suffix b ∧ (skip (DotWitness.suffix b)).1=DotWitness.suffix b := by
  cases n with
  | zero =>
    have start : ∃rest : Word, DotWitness.suffix b=true::true::true::false::false::rest := by
      simp [DotWitness.suffix,DotWitness.rightRows,Positive.encode,Positive.bytes,row,DotWitness.node,
        CNF.Clause.relabel,frame,emitLiteral,Nat.zero_bits]
    obtain ⟨rest,start⟩ := start
    rw [start]
    have stays := skip_stop (w:=true::true::true::false::false::rest) rfl
    exact ⟨by rw [clean]; exact stays,stays⟩
  | succ n =>
    let j : Fin (n+1) := 0
    obtain ⟨F,h⟩ : ∃ F,DotWitness.rightRows b=DotWitness.row j (b j) false false::F := by
      unfold DotWitness.rightRows
      rw [List.finRange_succ]
      exact ⟨_,rfl⟩
    have rendered : DotWitness.suffix b=row (DotWitness.row j (b j) false false)++(Positive.bytes F++[false]) := by
      rw [DotWitness.suffix,h,Positive.encode]
      simp [Positive.bytes,List.append_assoc]
    obtain ⟨tail,shape⟩ : ∃tail,DotWitness.suffix b=headName true (DotWitness.data j).val.bits (true::tail) := by
      rw [rendered,DotWitness.row,first_literal]
      exact ⟨_,rfl⟩
    obtain ⟨v,ds,spelling⟩ := List.exists_cons_of_ne_nil (data_digits j)
    rw [shape,spelling]
    change (clean false (true::true::true::true::v::(digitsCode ds++true::tail))).1=_ ∧ _
    exact ⟨by rw [clean]; exact congrArg (fun r=>true::true::true::true::v::r) (address_more ds tail),skip_stop rfl⟩

private theorem gap_succ (n g : ℕ) : DotSpacer.gap n (g+1)=marker++DotSpacer.gap n g := by
  simp only [DotSpacer.gap,DotSpacer.rows,List.replicate_succ,Positive.bytes,List.flatMap_cons]
  simp [row,Positive.taut,CNF.Clause.relabel,frame,emitLiteral,marker,Nat.zero_bits]

private theorem skip_all (b : Bits n) (g : ℕ) :
    (skip (DotSpacer.gap n g++DotWitness.suffix b)).1=DotWitness.suffix b := by
  induction g with
  | zero => exact (after b).2
  | succ g ih => rw [gap_succ,List.append_assoc,skip_marker,ih]

private theorem middle (b : Bits n) (g : ℕ) :
    (clean false (DotSpacer.gap n g++DotWitness.suffix b)).1=DotWitness.suffix b := by
  cases g with
  | zero => exact (after b).1
  | succ g =>
    rw [gap_succ,List.append_assoc,clean]
    change (skip (marker++(DotSpacer.gap n g++DotWitness.suffix b))).1=_
    rw [skip_marker,skip_all]

theorem unspace_file (g : ℕ) (a b : Bits n) : unspace (DotSpacer.file g a b)=DotWitness.file a b := by
  have split : DotSpacer.file g a b=DotWitness.filePrefix a++(DotSpacer.gap n g++DotWitness.suffix b) := by
    simp only [DotSpacer.file,DotSpacer.formula,DotWitness.filePrefix,DotSpacer.gap,DotWitness.suffix,
      Positive.encode,Positive.bytes,List.flatMap_append,List.append_assoc]
  rw [split,DotWitness.file_split]
  change (clean false (DotWitness.filePrefix a++_)).1=_
  exact (before a (List.finRange n) (DotSpacer.gap n g++DotWitness.suffix b)).trans
    (congrArg (DotWitness.filePrefix a++·) (middle b g))

def solve (w : Word) : Word := DotWitness.solve (unspace w)

theorem solve_file (g : ℕ) (a b : Bits n) : solve (DotSpacer.file g a b)=List.ofFn (DotWitness.witness a b) := by
  rw [solve,unspace_file,DotWitness.solve_file]

theorem packed_accepts (g : ℕ) (a b : Bits n) :
    ∃p,SpectralRawFormula.parse (DotSpacer.file g a b)=some p ∧
      (solve (DotSpacer.file g a b)).length=p.names.length ∧
      p.formula.eval (assignment (solve (DotSpacer.file g a b)))=true := by
  refine ⟨_,DotSpacer.parsed g a b,by simp [solve_file],?_⟩
  rw [Padded.dense,CNF.eval_relabel]
  exact (DotSpacer.forced g a b _).mpr (by
    funext i
    simp only [Function.comp_apply,solve_file,assignment,Padded.coordinate,List.getElem?_ofFn,
      dif_pos i.isLt,Option.getD_some])

def report (w : Word) : Word × ℕ :=
  let filtered := filterReport w
  let decoded := DotWitness.report filtered.1
  (decoded.1,filtered.2+decoded.2)

theorem report_value (w : Word) : (report w).1=solve w := DotWitness.report_value _

theorem report_work (w : Word) : (report w).2≤9*w.length+26 := by
  have bound := filter_bounds w
  have decode := DotWitness.report_work (unspace w)
  change (filterReport w).2+(DotWitness.report (unspace w)).2≤_
  omega

theorem reported_witness (g : ℕ) (a b : Bits n) : let w:=DotSpacer.file g a b
    (report w).1=List.ofFn (DotWitness.witness a b) ∧ (report w).2≤9*w.length+26 :=
  ⟨(report_value _).trans (solve_file g a b),report_work _⟩

end PhysicalPnp.FixedSearch.DotSpacerReader
