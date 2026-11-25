import PhysicalPnp.SharingCircleSize
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Emit canonical station packets with a tail-recursive fold. The ledger
charges a fixed allowance per packet for the twelve clause headers, 27
literal occurrences, station-index arithmetic and indexed rail and copy
lookups. An index word can address any station on the current board. Each
digit step, copied bit and list traversal is charged through the length of
the actual packet. The final reversal is also charged. -/
namespace PhysicalPnp.WiringSingleRail.Writer

open Std.Sat (CNF)
open SharingCircle (Order)
open ClauseEnergyPolynomial (Meter)
open private frame emitFormula emitLiteral from PhysicalPnp.HistoryCNF

private def payload (F : CNF ℕ) : Word := F.flatMap fun c => true::frame emitLiteral c

private theorem terminated (F : CNF ℕ) : payload F++[false]=emitFormula F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change ((true::frame emitLiteral c)++payload cs)++[false]=true::(frame emitLiteral c++emitFormula cs)
    rw [List.append_assoc,ih]
    rfl

def packet (e p : Order n) (i : Fin n) : Word :=
  payload ((SharingCircle.block e p i).relabel (fun s => (finProdFinEquiv s).val))

private theorem chunks_eq (e p : Order n) :
    (List.finRange n).flatMap (packet e p) ++ [false]=SharingCircle.word e p := by
  have combine (is : List (Fin n)) : is.flatMap (packet e p) =
      payload (CNF.relabel (fun s => (finProdFinEquiv s).val) (is.flatMap (SharingCircle.block e p))) := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons,ih,packet,payload,CNF.relabel,List.map_append,List.flatMap_append]
  rw [combine,terminated,SharingCircle.word,HistoryCNF.serialize,SharingCircle.coded,CNF.relabel_relabel]
  rfl

private def emitPacket (e p : Order n) (state : Meter Word) (i : Fin n) : Meter Word :=
  let bytes := packet e p i
  ⟨bytes.reverseAux state.value,state.work+256+16*bytes.length⟩

private theorem loop (e p : Order n) (is : List (Fin n)) (s : Meter Word) :
    (is.foldl (emitPacket e p) s).value.reverse=s.value.reverse++is.flatMap (packet e p) ∧
    (is.foldl (emitPacket e p) s).work=s.work+256*is.length+16*(is.flatMap (packet e p)).length := by
  induction is generalizing s with
  | nil => simp
  | cons i is ih =>
    obtain ⟨bytes,cost⟩ := ih (emitPacket e p s i)
    simp only [List.foldl_cons,List.flatMap_cons,List.length_cons,List.length_append]
    constructor
    · simpa [emitPacket,List.append_assoc] using bytes
    · rw [cost]
      dsimp only [emitPacket]
      omega

def emit (e p : Order n) : Meter Word :=
  let state := (List.finRange n).foldl (emitPacket e p) ⟨[],2*n+1⟩
  ⟨(false::state.value).reverse,state.work+state.value.length+3⟩

theorem emit_value (e p : Order n) : (emit e p).value=SharingCircle.word e p := by
  obtain ⟨rev,_⟩ := loop e p (List.finRange n) ⟨[],2*n+1⟩
  simpa [emit,List.reverse_cons,rev] using chunks_eq e p

theorem emit_work (e p : Order n) : (emit e p).work ≤ 258*n+17*(SharingCircle.word e p).length+4 := by
  obtain ⟨rev,cost⟩ := loop e p (List.finRange n) ⟨[],2*n+1⟩
  have len := congrArg List.length rev
  have printed := congrArg List.length (chunks_eq e p)
  simp only [List.length_reverse,List.length_append,List.length_nil,List.length_singleton,List.length_finRange] at len cost printed
  dsimp only [emit]
  omega

end PhysicalPnp.WiringSingleRail.Writer
