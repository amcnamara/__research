import PhysicalPnp.WiringCurveDiscoveryWork

/-! The indexed discovery meter reads parsed natural names. Even an
unsupported input cannot encode an operand with more significant bits
than the original file contains. Rebuilding uses only the named sites
of the materialized candidate. -/
namespace PhysicalPnp.WiringCurve.Discovery.Work

open Std.Sat SharingCircle
open private sites_le parsed_size from PhysicalPnp.WiringCurveDiscoveryWork

private theorem numeral_width (ds : Word) : (ds.foldr Nat.bit 0).size≤ds.length := by
  induction ds with
  | nil=>simp
  | cons b ds ih=>
    rw [List.foldr_cons,List.length_cons]
    by_cases z:Nat.bit b (ds.foldr Nat.bit 0)=0
    · rw [z];simp
    · rw [Nat.size_bit z];omega

private theorem part (f : α→ℕ) (x : α) (xs : List α) (member : x∈xs) : f x≤(xs.map f).sum := by
  induction xs with
  | nil=>simp at member
  | cons y ys ih=>rcases List.mem_cons.mp member with rfl|rest
                  · simp
                  · have h:=ih rest;simp;omega

theorem parsed_bits (x : Word) (F : Rows) (parsed : HistoryCNF.parse x=some F)
    (c : CNF.Clause ℕ) (cl : c∈F) (l : ℕ×Bool) (lit : l∈c) : l.1.size≤x.length := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff ..).mp parsed
  obtain ⟨raw,rc,rfl⟩:=List.mem_map.mp cl
  obtain ⟨token,mem,rfl⟩:=List.mem_map.mp lit
  have token_size:=numeral_width token.1
  have inside:=part (fun t : BinarySATRaw.Literal=>t.1.length) token raw mem
  have overall:=part (fun row : List BinarySATRaw.Literal=>(row.map (fun t=>t.1.length)).sum) raw R rc
  dsimp only at inside overall
  change (token.1.foldr Nat.bit 0).size≤_
  rw [SpectralRawFormula.code_length];unfold SpectralRawFormula.digitCount;omega

theorem rebuilt_name (x : Word) (F : Rows) (z : Candidate) (parsed : HistoryCNF.parse x=some F)
    (built : proposal F=some z) (c : CNF.Clause ℕ) (cl : c∈source z.table.get) (l : ℕ×Bool) (lit : l∈c) :
    l.1<4*x.length := by
  obtain ⟨row,_,rfl⟩:=List.mem_map.mp cl
  obtain ⟨i,_,rfl⟩:=List.mem_map.mp lit
  change i.1.val<_
  have n:=(sites_le F z built).trans (parsed_size x F parsed)
  have h:=i.1.isLt;omega

end PhysicalPnp.WiringCurve.Discovery.Work
