import PhysicalPnp.FixedSearchDotWitnessFiles
import PhysicalPnp.FixedSearchDotWitnessSize

/-! Move the two independent halves apart by a specified number of
ordinary, semantically neutral raw clauses. Every bit position in that
spacer is a valid physical cut for the same first witness question. -/
namespace PhysicalPnp.FixedSearch.DotSpacer

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open DotWitness (width leftRows rightRows witness dot prefixBits suffix cut)
open private directory from PhysicalPnp.FixedSearchDotWitnessFiles
open private row_coordinate from PhysicalPnp.FixedSearchPadded
open private taut_accepted row_length from PhysicalPnp.FixedSearchPositiveFiles
open private early late from PhysicalPnp.FixedSearchCrossingFiles

def rows (n g : ℕ) : CNF (Fin (width n)) := List.replicate g (Positive.taut 0)
def gap (n g : ℕ) := Positive.bytes (rows n g)
def formula (g : ℕ) (a b : Bits n) := leftRows a ++ rows n g ++ rightRows b
def file (g : ℕ) (a b : Bits n) := HistoryCNF.serialize (formula g a b)
def query (g : ℕ) (a b : Bits n) := HistoryCNF.serialize (pin (formula g a b) 0 false)

private theorem neutral (g : ℕ) (z : Bits (width n)) : (rows n g).eval z = true := by
  simp [rows,CNF.eval,List.all_eq_true,taut_accepted,List.mem_replicate]

theorem forced (g : ℕ) (a b : Bits n) (v : Bits (width n)) :
    (formula g a b).eval v = true ↔ v = witness a b := by
  simpa only [formula,DotWitness.formula,CNF.eval_append,neutral,Bool.and_true] using DotWitness.forced a b v

theorem satisfiable (g : ℕ) (a b : Bits n) : HistoryCNF.BinarySAT (file g a b) :=
  (HistoryCNF.serialize_sat_iff _).mpr ⟨_,(forced g a b _).mpr rfl⟩

theorem parsed (g : ℕ) (a b : Bits n) : SpectralRawFormula.parse (file g a b) =
    some ⟨List.range (width n),Padded.dense (formula g a b)⟩ := by
  have names : SpectralRawFormula.names ((formula g a b).relabel Fin.val) = List.range (width n) := by
    unfold formula rightRows
    rw [←List.append_assoc]
    exact directory _
  rw [file,SpectralRawFormula.parse,HistoryCNF.parse_serialize]
  apply congrArg some
  unfold SpectralRawFormula.pack
  dsimp only
  rw [names]
  apply congrArg (SpectralRawFormula.Packed.mk (List.range (width n)))
  simp [Padded.dense,CNF.relabel,List.map_map,Function.comp_def,row_coordinate]

theorem first_reply (g : ℕ) (a b : Bits n) (ask : Word → Bool) (hit : (trial ask (file g a b)).isSome = true) :
    ask (query g a b) = dot a b := by
  obtain ⟨v,valid,answer⟩ := (Disagreement.trial_iff ask (parsed g a b)).mp hit
  have unique : v ∘ Padded.coordinate = witness a b :=
    (forced g a b _).mp (by simpa only [Padded.dense,CNF.eval_relabel] using valid)
  have head : v (Padded.coordinate 0) = !dot a b := (congrFun unique 0).trans (DotWitness.witness_zero a b)
  rw [ParityWitness.coordinates,List.finRange_succ_eq_map,List.map_cons] at answer
  have first := answer _ (List.mem_cons_self ..)
  change ask (HistoryCNF.serialize (pin (Padded.dense (formula g a b)) (Padded.coordinate 0) false)) = _ at first
  simpa only [ParityWitness.dense_pin,head,Bool.not_not,query] using first

theorem gap_length (n g : ℕ) : (gap n g).length = 8*g := by
  have width8 : (Positive.bytes ([Positive.taut 0] : CNF (Fin (width n)))).length = 8 := by
    simp [Positive.bytes,row_length,Positive.taut]
  induction g with
  | zero => rfl
  | succ g ih =>
    have eq : gap n (g+1) = Positive.bytes ([Positive.taut 0] : CNF (Fin (width n))) ++ gap n g := by
      simp [gap,rows,List.replicate_succ,Positive.bytes]
    rw [eq,List.length_append,width8,ih,Nat.mul_succ,Nat.add_comm]

theorem spelling (g : ℕ) (a b : Bits n) :
    query g a b = (prefixBits a ++ gap n g) ++ suffix b := by
  change HistoryCNF.serialize ((pin (leftRows a) 0 false ++ rows n g) ++ rightRows b) = _
  simp only [prefixBits,gap,suffix,Positive.encode,Positive.bytes,List.flatMap_append,List.append_assoc]

theorem size (g : ℕ) (a b : Bits n) : (file g a b).length = (DotWitness.file a b).length+8*g := by
  have split : file g a b = (DotWitness.filePrefix a ++ gap n g) ++ suffix b := by
    simp only [file,formula,DotWitness.filePrefix,gap,suffix,Positive.encode,Positive.bytes,
      List.flatMap_append,List.append_assoc]
  rw [split,DotWitness.file_split]
  simp only [List.length_append,gap_length]
  omega

def cuts (n g : ℕ) : Finset ℤ := Finset.Ico (cut n : ℤ) ((cut n : ℤ)+(8*g : ℕ))

theorem count (n g : ℕ) : (cuts n g).card = 8*g := by
  simp [cuts,Int.card_Ico]
  omega

theorem positive {k : ℤ} (hk : k ∈ cuts n g) : 0 < k := by
  have lo := (Finset.mem_Ico.mp hk).1
  have h := DotWitness.cut_pos n
  omega

theorem before (a b b' : Bits n) (k : ℤ) (hk : k ∈ cuts n g) (i : ℤ) (hi : i<k) :
    layout (query g a b) [] i = layout (query g a b') [] i := by
  rw [spelling,spelling]
  apply early
  rw [List.length_append,DotWitness.prefix_length,gap_length]
  have last := (Finset.mem_Ico.mp hk).2
  push_cast
  omega

theorem after (a a' b : Bits n) (k : ℤ) (hk : k ∈ cuts n g) (i : ℤ) (hi : k ≤ i) :
    layout (query g a b) [] i = layout (query g a' b) [] i := by
  rw [spelling,spelling,List.append_assoc,List.append_assoc]
  apply late _ _ _ ((DotWitness.prefix_length a).trans (DotWitness.prefix_length a').symm)
  rw [DotWitness.prefix_length]
  exact (Finset.mem_Ico.mp hk).1.trans hi

end PhysicalPnp.FixedSearch.DotSpacer
