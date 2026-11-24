import PhysicalPnp.FixedSearchDotWitness

/-! The positive file's dense parser orders all names by their original
numerical indices. Its first concrete witness query splits at a tape position
which depends only on the common input dimension. -/
namespace PhysicalPnp.FixedSearch.DotWitness

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open SpectralRawFormula (names occurrences)
open private row from PhysicalPnp.SpectralRawFormula
open private row_coordinate from PhysicalPnp.FixedSearchPadded
open private row_length from PhysicalPnp.FixedSearchPositiveFiles
open private frame emitLiteral from PhysicalPnp.HistoryCNF
open private early late from PhysicalPnp.FixedSearchCrossingFiles

private theorem twice_dedup (ns : List ℕ) : (ns.flatMap (fun i => [i,i])).dedup = ns.dedup := by
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append,
      List.dedup_cons_of_mem (List.mem_cons_self ..)]
    by_cases h : i ∈ ns
    · rw [List.dedup_cons_of_mem (by simpa using h), List.dedup_cons_of_mem h, ih]
    · rw [List.dedup_cons_of_not_mem (by simpa using h), List.dedup_cons_of_not_mem h, ih]

private theorem pad_names (d : ℕ) : names ((Positive.pad d).relabel Fin.val) = List.range d := by
  have occ : occurrences ((Positive.pad d).relabel Fin.val) =
      (List.range d).flatMap (fun i => [i,i]) := by
    rw [← List.map_coe_finRange d]
    simp [Positive.pad, Positive.taut, occurrences, CNF.relabel, CNF.Clause.relabel,
      List.ofFn_eq_map, List.flatMap_map, Function.comp_def]
    simpa only [List.flatMap_map, Function.comp_def] using
      congrArg (List.flatMap (fun i : ℕ => [i,i])) (List.map_coe_finRange d)
  rw [names, occ, twice_dedup, List.nodup_range.dedup]

private theorem directory (pre : CNF (Fin d)) :
    names ((pre ++ Positive.pad d).relabel Fin.val) = List.range d := by
  have sub : occurrences (pre.relabel Fin.val) ⊆ occurrences ((Positive.pad d).relabel Fin.val) := by
    intro j present
    rw [← List.mem_dedup]
    change j ∈ names ((Positive.pad d).relabel Fin.val)
    rw [pad_names, List.mem_range]
    obtain ⟨c,hc,inC⟩ := List.mem_flatMap.mp present
    obtain ⟨c',_,rfl⟩ := List.mem_map.mp hc
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inC
    obtain ⟨l',_,rfl⟩ := List.mem_map.mp hl
    exact l'.1.isLt
  unfold names
  rw [CNF.relabel_append]
  change ((pre.relabel Fin.val ++ (Positive.pad d).relabel Fin.val).flatMap _).dedup = _
  rw [List.flatMap_append]
  change (occurrences (pre.relabel Fin.val) ++ occurrences ((Positive.pad d).relabel Fin.val)).dedup = _
  rw [List.Subset.dedup_append_right sub]
  exact pad_names d

theorem names_formula (a b : Bits n) : names ((formula a b).relabel Fin.val) = List.range (width n) := by
  unfold formula rightRows
  rw [← List.append_assoc]
  exact directory _

theorem parsed (a b : Bits n) : SpectralRawFormula.parse (file a b) =
    some ⟨List.range (width n), Padded.dense (formula a b)⟩ := by
  rw [file, SpectralRawFormula.parse, HistoryCNF.parse_serialize]
  apply congrArg some
  unfold SpectralRawFormula.pack
  dsimp only
  rw [names_formula]
  apply congrArg (SpectralRawFormula.Packed.mk (List.range (width n)))
  simp [Padded.dense, CNF.relabel, List.map_map, Function.comp_def, row_coordinate]

theorem first_issued (a b : Bits n) (ask : Word → Bool) :
    (choose ask (Padded.dense (formula a b)) (List.finRange (List.range (width n)).length)).queries.head? =
      some (query a b) := by
  rw [ParityWitness.coordinates, List.finRange_succ_eq_map, List.map_cons]
  exact congrArg some (ParityWitness.dense_pin _ _ _)

/-- Any guest that returns a checked model on this positive file answered the split first query correctly. -/
theorem first_reply (a b : Bits n) (ask : Word → Bool) (hit : (trial ask (file a b)).isSome = true) :
    ask (query a b) = dot a b := by
  obtain ⟨z, valid, questions⟩ := (Disagreement.trial_iff ask (parsed a b)).mp hit
  have unique : z ∘ Padded.coordinate = witness a b :=
    (forced a b _).mp (by simpa only [Padded.dense, CNF.eval_relabel] using valid)
  have head : z (Padded.coordinate 0) = !dot a b := (congrFun unique 0).trans (witness_zero a b)
  rw [ParityWitness.coordinates, List.finRange_succ_eq_map, List.map_cons] at questions
  have h := questions _ (List.mem_cons_self ..)
  change ask (HistoryCNF.serialize (pin (Padded.dense (formula a b)) (Padded.coordinate 0) false)) = _ at h
  simpa only [ParityWitness.dense_pin, head, Bool.not_not, query] using h

def filePrefix (a : Bits n) : Word := Positive.bytes (leftRows a)
def prefixBits (a : Bits n) : Word := Positive.bytes (pin (leftRows a) 0 false)
def suffix (b : Bits n) : Word := HistoryCNF.serialize (rightRows b)

theorem file_split (a b : Bits n) : file a b = filePrefix a ++ suffix b := by
  simp only [file, formula, filePrefix, suffix, Positive.encode, Positive.bytes,
    List.flatMap_append, List.append_assoc]

theorem query_split (a b : Bits n) : query a b = prefixBits a ++ suffix b := by
  change HistoryCNF.serialize (pin (leftRows a) 0 false ++ rightRows b) = _
  simp only [prefixBits, suffix, Positive.encode, Positive.bytes, List.flatMap_append, List.append_assoc]

private def sites (F : CNF (Fin d)) := F.map (List.map Prod.fst)

private theorem bytes_shape (F G : CNF (Fin d)) (same : sites F = sites G) :
    (Positive.bytes F).length = (Positive.bytes G).length := by
  let size (ns : List (Fin d)) := 2 + (ns.map (fun i => 3 + 2*i.val.size)).sum
  have sum (A : CNF (Fin d)) : (Positive.bytes A).length = ((sites A).map size).sum := by
    simp only [Positive.bytes, List.length_flatMap, sites, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, size, row_length, List.map_map]
    rfl
  rw [sum, sum, same]

private theorem left_sites (a a' : Bits n) : sites (leftRows a) = sites (leftRows a') := by
  simp [sites, leftRows, List.map_map, Function.comp_def]

private theorem right_sites (b b' : Bits n) : sites (rightRows b) = sites (rightRows b') := by
  have gates (is : List (Fin n)) :
      sites (is.flatMap (fun i => gate i (b i))) = sites (is.flatMap (fun i => gate i (b' i))) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      change sites (gate i (b i) ++ _) = sites (gate i (b' i) ++ _)
      exact congrArg₂ List.append (show sites (gate i (b i)) = sites (gate i (b' i)) from rfl) ih
  simp only [rightRows, sites, List.map_append]
  rw [show List.map (List.map Prod.fst) ((List.finRange n).flatMap (fun i => gate i (b i))) = _ from gates _]
  rfl

def cut (n : ℕ) := (prefixBits (fun _ : Fin n => false)).length

theorem pin_spelling (a : Bits n) : prefixBits a = [true,true,false,false,false] ++ filePrefix a := by
  change (true :: frame emitLiteral (CNF.Clause.relabel Fin.val ([(0,false)] : CNF.Clause (Fin (width n))))) ++
    filePrefix a = _
  simp [CNF.Clause.relabel, frame, emitLiteral]

theorem cut_pos (n : ℕ) : 0 < cut n := by
  unfold cut
  rw [pin_spelling, List.length_append]
  simp

theorem prefix_length (a : Bits n) : (prefixBits a).length = cut n := by
  apply bytes_shape
  exact congrArg ([(0 : Fin (width n))] :: ·) (left_sites a _)

theorem filePrefix_length (a a' : Bits n) : (filePrefix a).length = (filePrefix a').length :=
  bytes_shape _ _ (left_sites a a')

theorem suffix_length (b b' : Bits n) : (suffix b).length = (suffix b').length := by
  simp only [suffix, Positive.encode, List.length_append]
  rw [bytes_shape _ _ (right_sites b b')]

theorem before (a b b' : Bits n) (i : ℤ) (h : i < cut n) :
    PhysicalPnp.layout (query a b) [] i = PhysicalPnp.layout (query a b') [] i := by
  rw [query_split, query_split]
  exact early _ _ _ (by rwa [prefix_length])

theorem after (a a' b : Bits n) (i : ℤ) (h : (cut n : ℤ) ≤ i) :
    PhysicalPnp.layout (query a b) [] i = PhysicalPnp.layout (query a' b) [] i := by
  rw [query_split, query_split]
  exact late _ _ _ ((prefix_length a).trans (prefix_length a').symm) (by rwa [prefix_length])

end PhysicalPnp.FixedSearch.DotWitness
