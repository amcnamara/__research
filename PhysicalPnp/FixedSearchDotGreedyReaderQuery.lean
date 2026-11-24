import PhysicalPnp.FixedSearchDotGreedyReader
import PhysicalPnp.FixedSearchDotGreedyReaderLoopPath
import PhysicalPnp.FixedSearchDotPathCover

/-! One fixed ordinary transition table answers every false-pin query
on the real greedy path. A query answer certifies raw SAT on that path.
For arbitrary signs of preceding pins the generalized row calculation
only predicts the underlying dot witness bit. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

open Std.Sat (CNF)
open QuantumRawParity (Bits)
open DotWitness (width witness)

theorem prefix_answer (g : ℕ) (a b : Bits n) (i : Fin (width n)) (ps : CNF (Fin (width n))) (last : Bool)
    (len : ps.length=i.val) (pos : PositivePins ps) :
    answer (HistoryCNF.serialize (ps++[(0,last)]::DotSpacer.formula g a b))= !(witness a b i) := by
  rw [answer_eq]
  exact rows_answer _ (rows_path g a b i ps last len pos)

theorem ordinary_query (g : ℕ) (a b : Bits n) (i : Fin (width n)) :
    answer (DotPath.query g a b i)= !(witness a b i) := by
  obtain ⟨ps,last,spelling,len,pos⟩ := query_prefix g a b i
  rw [spelling]
  exact prefix_answer g a b i ps last len pos

theorem native_query (g : ℕ) (a b : Bits n) (i : Fin (width n)) :
    let w:=DotPath.query g a b i
    (predictor.run (predictor.initial w []) (8*(w.length+2)^2)).control=.halt (!(witness a b i)) := by
  dsimp only
  rw [native_answer,ordinary_query]

theorem predicts : DotPath.Predicts predictor 8 := fun _ g a b i=>native_query g a b i

theorem checked_trial (g : ℕ) (a b : Bits n) :
    trial answer (DotSpacer.file g a b)=some (List.ofFn (witness a b)) :=
  DotPath.checked g a b answer (ordinary_query g a b)

private theorem prior_true (v : Fin d→Bool) (ls : List (Fin d)) : (DotPath.prior v ls).eval v=true := by
  simp [DotPath.prior,CNF.eval,CNF.Clause.eval,List.all_eq_true]

theorem query_truth (g : ℕ) (a b : Bits n) (i : Fin (width n)) :
    answer (DotPath.query g a b i)=HistoryCNF.binarySATLanguage (DotPath.query g a b i) := by
  rw [ordinary_query]
  apply Bool.eq_iff_iff.mpr
  rw [Bool.not_eq_true',HistoryCNF.binarySATLanguage_correct,DotPath.query,HistoryCNF.serialize_sat_iff]
  simp only [pin_eval,CNF.eval_append,Bool.and_eq_true,DotSpacer.forced]
  exact ⟨fun h=>⟨_,h,prior_true _ _,rfl⟩,fun ⟨_,h,_,eq⟩=>eq ▸ h⟩

/-- This sums the native predictor deadlines only. Query serialization
and management of the enclosing greedy loop are separate operations. -/
theorem prediction_time (g : ℕ) (a b : Bits n) :
    let L:=(DotSpacer.file g a b).length
    (∑i : Fin (width n), 8*((DotPath.query g a b i).length+2)^2)≤8*L*(2*L+2)^2 := by
  let L:=(DotSpacer.file g a b).length
  have sites : width n≤L := by
    simpa only [List.length_range] using (SpectralRawFormula.parameter_bounds _ _ (DotSpacer.parsed g a b)).1
  change _≤8*L*(2*L+2)^2
  calc
    _ ≤ ∑_i : Fin (width n), 8*(2*L+2)^2 := Finset.sum_le_sum (fun i _=>
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right (DotPath.query_length g a b i) 2) 2))
    _ = 8*(width n)*(2*L+2)^2 := by simp; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 sites)

end PhysicalPnp.FixedSearch.DotGreedyReader
