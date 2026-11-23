import PhysicalPnp.WarmEqualityChain
import PhysicalPnp.WarmOutputSectorsLayout

/-! Exact clause and literal counts, common physical addresses and the cost
of the standard binary CNF encoding for the entire chain family. -/
namespace PhysicalPnp.WarmEqualityChain

open LocalReferenceSpin (literalCount)
open IsingPinnedFeasibility (patchId gauge selector)
open IsingTwoTrackVerifier (order)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

private theorem flatten_literals (L : List (LocalReferenceSpin.Formula d)) :
    literalCount L.flatten = (L.map literalCount).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => simp only [List.flatten_cons,literalCount,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons,literalCount] at ih ⊢; rw [ih]

theorem clauses (n : ℕ) (b : Bool) : (formula n b).length=2*n+2 := by
  simp only [formula,List.length_append,LocalCNF.each,List.length_flatten,List.map_ofFn,List.sum_ofFn]
  simp [link,Nat.mul_comm,Nat.add_comm]

theorem literals (n : ℕ) (b : Bool) : literalCount (formula n b)=4*n+2 := by
  have links : literalCount (LocalCNF.each (fun i : Fin n => link i))=4*n := by
    rw [LocalCNF.each,flatten_literals,List.map_ofFn,List.sum_ofFn]
    simp [literalCount,link,Nat.mul_comm]
  change 1+(1+literalCount (LocalCNF.each (fun i : Fin n => link i))) = _
  omega

theorem records (n : ℕ) (b : Bool) : LocalCNF.records (formula n b)=6*n+4 := by
  rw [WarmOutputSectors.records_eq,clauses,literals]
  omega

abbrev word (n : ℕ) (b : Bool) := HistoryCNF.serialize (formula n b)

theorem word_size (n : ℕ) (b : Bool) : (word n b).length ≤ 1+(2*(n+1).size+3)*(6*n+4) := by
  simpa only [records] using HistoryCNF.serialize_length (formula n b)

theorem word_lengths (n : ℕ) (b c : Bool) : (word n b).length=(word n c).length := by
  simp [word,formula,HistoryCNF.serialize,Std.Sat.CNF.relabel,Std.Sat.CNF.Clause.relabel,emitFormula,frame,emitLiteral]

theorem word_grows (n : ℕ) (b : Bool) : 2*n+2 ≤ (word n b).length := by
  have lower {d : ℕ} (F : LocalReferenceSpin.Formula d) : F.length ≤ (HistoryCNF.serialize F).length := by
    induction F with
    | nil => exact Nat.zero_le _
    | cons c cs ih =>
      have piece : ∃ p : Word, HistoryCNF.serialize (c::cs)=true :: (p++HistoryCNF.serialize cs) := ⟨_,rfl⟩
      obtain ⟨p,h⟩ := piece
      simp only [h,List.length_cons,List.length_append]
      omega
  simpa only [clauses] using lower (formula n b)

theorem word_decision (n : ℕ) (b : Bool) : HistoryCNF.BinarySAT (word n b) ↔ b=true := by
  rw [HistoryCNF.serialize_sat_iff]
  simp [eval_iff]

theorem layout (n : ℕ) (b c : Bool) : order (formula n b)=order (formula n c) ∧
    (patchId (formula n b) gauge).val=(patchId (formula n c) gauge).val ∧
    (patchId (formula n b) selector).val=(patchId (formula n c) selector).val :=
  WarmOutputSectors.shape_layout _ _ rfl (shape n b c)

end PhysicalPnp.WarmEqualityChain
