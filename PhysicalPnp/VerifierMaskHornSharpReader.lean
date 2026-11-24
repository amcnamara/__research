import PhysicalPnp.VerifierMaskHornSharpPacked
import PhysicalPnp.VerifierMaskHornSelect

/-! The actual parser, cover optimizer, Horn solver and physical mask writer
together attain the calculated threshold on the same raw file. -/
namespace PhysicalPnp.VerifierMaskHornSharp

open Std.Sat FixedSearch
open VerifierMaskHornSelect (recover raw_iff)

theorem recover_iff (k m : ℕ) :
    (recover k (file m)).isSome=true ↔ 0<m ∧ m-1≤k := by
  have yes : (∃a,(Padded.dense (formula m)).eval a=true) ↔ 0<m :=
    (observe_dense (formula m) (fun _ F=>∃a,F.eval a=true)).trans (model_iff m)
  exact (raw_iff (k:=k) (parsed m)).trans (and_congr yes (packed_signed_budget m k))

/-- At equality in the strict 2^(k+2)−1 guarantee the reader can miss a
satisfiable file. Raising its budget by one returns an accepted mask. -/
theorem boundary (k : ℕ) :
    HistoryCNF.binarySATLanguage (file (k+2))=true ∧
    Nat.card (VerifierProjectionLine.Fiber (file (k+2)) true)=2^(k+2)-1 ∧
    recover k (file (k+2))=none ∧
    ∃w,recover (k+1) (file (k+2))=some w ∧ BinarySATVerifier.accepts (file (k+2)) w=true := by
  have no : recover k (file (k+2))=none := by
    cases found : recover k (file (k+2)) with
    | none => rfl
    | some w =>
      have h:=(recover_iff k (k+2)).mp (by simp [found])
      omega
  have higher := (recover_iff (k+1) (k+2)).mpr (by omega)
  obtain ⟨w,hit⟩:=Option.isSome_iff_exists.mp higher
  exact ⟨(file_sat_iff _).mpr (by omega),fiber_card _,no,w,hit,VerifierMaskHornSelect.recover_sound _ _ _ hit⟩

end PhysicalPnp.VerifierMaskHornSharp
