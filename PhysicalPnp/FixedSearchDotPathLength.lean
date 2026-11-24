import PhysicalPnp.FixedSearchDotPath

/-! Charge every unit pin to the bytes of its own entry in the file's trailing
tautology directory. Polarity and the order of the distinct pins are arbitrary. -/
namespace PhysicalPnp.FixedSearch.DotPath

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open private row row_length ofFn_bytes from PhysicalPnp.FixedSearchPositiveFiles

/-- Distinct signed unit rows use at most the bytes in the full tautology directory. -/
theorem distinct_pin_bytes (entries : List (Fin d × Bool))
    (distinct : (entries.map Prod.fst).Nodup) :
    (Positive.bytes (entries.map (fun e => [e]))).length ≤ (Positive.bytes (Positive.pad d)).length := by
  let cost (i : Fin d) := 5+2*i.val.size
  have one (e : Fin d × Bool) : (row [e]).length = cost e.1 := by
    simp [row_length,cost]
    omega
  have spelled : (Positive.bytes (entries.map (fun e => [e]))).length =
      ((entries.map Prod.fst).map cost).sum := by
    simp only [Positive.bytes,List.flatMap_map,List.length_flatMap,List.map_map,Function.comp_def,one]
  rw [spelled,←List.sum_toFinset _ distinct,Positive.pad,ofFn_bytes]
  calc
    _ ≤ ∑ i : Fin d, cost i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      simp [Positive.taut,row_length,cost]
      omega

theorem with_pins_length (F : CNF (Fin d)) (entries : List (Fin d × Bool))
    (distinct : (entries.map Prod.fst).Nodup)
    (directory : (Positive.bytes (Positive.pad d)).length ≤ (Positive.bytes F).length) :
    (HistoryCNF.serialize (entries.map (fun e => [e]) ++ F)).length ≤ 2*(HistoryCNF.serialize F).length := by
  have cost := (distinct_pin_bytes entries distinct).trans directory
  have appended : Positive.bytes (entries.map (fun e => [e]) ++ F) =
      Positive.bytes (entries.map (fun e => [e])) ++ Positive.bytes F := List.flatMap_append ..
  simp only [Positive.encode,appended,List.length_append,List.length_cons,List.length_nil] at ⊢
  omega

private theorem prefix_distinct (i : Fin d) :
    (i::((List.finRange d).take i.val).reverse).Nodup := by
  have good : i.val < (List.finRange d).length := by simp
  have next := List.take_succ_eq_append_getElem good
  have atSite : (List.finRange d)[i.val] = i := by simp
  rw [atSite] at next
  have nd := (List.nodup_finRange d).sublist (List.take_sublist (i.val+1) (List.finRange d))
  simpa only [next,List.reverse_append,List.reverse_singleton,List.singleton_append] using List.nodup_reverse.mpr nd

private theorem spacer_directory (g : ℕ) (a b : Bits n) :
    (Positive.bytes (Positive.pad (DotWitness.width n))).length ≤
      (Positive.bytes (DotSpacer.formula g a b)).length := by
  simp only [DotSpacer.formula,DotWitness.rightRows,Positive.bytes,
    List.flatMap_append,List.length_append]
  omega

/-- Every exact query made along the successful witness path uses at most
twice the number of raw bits in the original spaced file. -/
theorem query_length (g : ℕ) (a b : Bits n) (i : Fin (DotWitness.width n)) :
    (query g a b i).length ≤ 2*(DotSpacer.file g a b).length := by
  let previous := (List.finRange (DotWitness.width n)).take i.val
  let entries := (i,false)::previous.reverse.map (fun j => (j,DotWitness.witness a b j))
  have distinct : (entries.map Prod.fst).Nodup := by
    simpa [entries,previous,List.map_map,Function.comp_def] using prefix_distinct i
  have spelled : entries.map (fun e => [e]) = [(i,false)] :: prior (DotWitness.witness a b) previous := by
    simp [entries,prior,List.map_map,Function.comp_def]
  have cost := with_pins_length (DotSpacer.formula g a b) entries distinct (spacer_directory g a b)
  rw [spelled] at cost
  exact cost

end PhysicalPnp.FixedSearch.DotPath
