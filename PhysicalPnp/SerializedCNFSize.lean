import PhysicalPnp.HistoryCNF

/-! Exact bit length of the public binary formula diagram, including clause
headers, polarities, framed indices and the final delimiter. -/

namespace PhysicalPnp.SerializedCNFSize

open Std.Sat
open private frame emitLiteral emitFormula framed_bits_length from PhysicalPnp.HistoryCNF

def digits (n : ℕ) := if n=0 then 0 else n.log2+1

theorem digits_spec (n : ℕ) : n.bits.length=digits n := by
  rw [Nat.size_eq_bits_len]
  by_cases h : n=0
  · simp [h,digits]
  · rw [digits,if_neg h]
    exact Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self)
      (Nat.succ_le_of_lt (Nat.lt_size.mpr (Nat.log2_self_le h)))

def body (c : CNF.Clause (Fin d)) := (c.map (fun l => 3+2*digits l.1.val)).sum
def length (F : CNF (Fin d)) := 1+(F.map (fun c => 2+body c)).sum

private theorem clause_size (c : CNF.Clause (Fin d)) :
    (frame emitLiteral (c.relabel Fin.val)).length = 1+body c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change (true :: (emitLiteral (l.1.val,l.2) ++ frame emitLiteral (CNF.Clause.relabel Fin.val ls))).length = _
    simp only [List.length_cons,List.length_append,emitLiteral,framed_bits_length,digits_spec,ih,body,
      List.map_cons,List.sum_cons]
    omega

theorem exact_size (F : CNF (Fin d)) : (HistoryCNF.serialize F).length=length F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change (true :: (frame emitLiteral (c.relabel Fin.val) ++ HistoryCNF.serialize cs)).length = _
    simp only [List.length_cons,List.length_append,clause_size,ih,length,List.map_cons,List.sum_cons]
    omega

end PhysicalPnp.SerializedCNFSize
