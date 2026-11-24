import PhysicalPnp.VerifierMaskSlotSuperposition

/-! A single private-register bit occupies one ordinary clean-line cell.
At its address there are two fixed local symbols, independent of the file
and its length. Changing the bit preserves every other microscopic cell. -/
namespace PhysicalPnp.VerifierMaskSlotPreparation

open BinarySATMembership (verifier)
open VerifierProjectionLine (maskSite)
open VerifierProjectionLine.Clean (prepared)
open VerifierProjectionLine.Superposition (Mask)
open private paired wall zip from PhysicalPnp.VerifierProjectionLine
open private record from PhysicalPnp.VerifierProjectionLineClean
open private at_delimiter from PhysicalPnp.HistoryBoundaryPreparation

attribute [local irreducible] BinarySATMembership.verifier
noncomputable section

abbrev Symbol := VerifierProjectionLine.Alphabet×Bool

def rail (b : Bool) : Symbol :=
  ((.blank,⟨verifier.device.load false (.bit b),verifier.device.load false .blank,verifier.device.load false .blank⟩),false)

theorem rail_injective : Function.Injective rail := by
  intro b c eq
  have h:=congrArg (fun z : Symbol=>z.1.2.value.1.1) eq
  change (Sum.inl (.bit b) : PhysicalPnp.Symbol verifier.workSymbols)=Sum.inl (.bit c) at h
  exact Mark.bit.inj (Sum.inl.inj h)

theorem at_mask (x : Word) (m : Mask x.length) (i : Fin x.length) :
    prepared x (List.ofFn m) false (maskSite x.length i)=rail (m i) := by
  let j:=x.length+1+i.val
  have after : x.length<j := by dsimp [j]; omega
  have zero_ : (j:ℤ)≠0 := by dsimp [j]; omega
  have offset : j-(x.length+1)=i.val := by dsimp [j]; omega
  have public_ : layout x [] (j:ℤ)=.blank := by rw [HistoryBoundaryNative.past_input _ _ _ after]; simp
  have private_ : layout x (List.ofFn m) (j:ℤ)=.bit (m i) := by
    rw [HistoryBoundaryNative.past_input _ _ _ after]
    simp [offset,List.getElem?_map,List.getElem?_ofFn,i.isLt]
  change ((layout x [] (j:ℤ),(⟨verifier.device.load (decide ((j:ℤ)=0)) (layout x (List.ofFn m) (j:ℤ)),_,_⟩ : ReversibleLine.Cell verifier.Site)),record false j)=_
  simp [rail,public_,private_,zero_,record,show j≠0 by omega]

private theorem mark_away (x : Word) (m : Mask x.length) (i : Fin x.length) (b : Bool)
    (j : ℕ) (away : j≠x.length+1+i.val) :
    layout x (List.ofFn (Function.update m i b)) (j:ℤ)=layout x (List.ofFn m) (j:ℤ) := by
  by_cases pre : j<x.length
  · exact (HistoryBoundaryNative.input_mark x _ ⟨j,pre⟩).trans (HistoryBoundaryNative.input_mark x _ ⟨j,pre⟩).symm
  by_cases eq : j=x.length
  · subst j; rw [at_delimiter,at_delimiter]
  have after : x.length<j := by omega
  rw [HistoryBoundaryNative.past_input _ _ _ after,HistoryBoundaryNative.past_input _ _ _ after]
  let u:=j-(x.length+1)
  change ((List.ofFn (Function.update m i b)).map Mark.bit)[u]?.getD .blank =
    ((List.ofFn m).map Mark.bit)[u]?.getD .blank
  by_cases lt_ : u<x.length
  · have ne : (⟨u,lt_⟩ : Fin x.length)≠i := by
      intro equal
      have idx:=congrArg Fin.val equal
      dsimp [u] at idx
      omega
    simp [List.getElem?_map,List.getElem?_ofFn,lt_,Function.update_of_ne ne]
  · simp [List.getElem?_map,List.getElem?_ofFn,lt_]

theorem update_rail (x : Word) (m : Mask x.length) (i : Fin x.length) (b : Bool) :
    prepared x (List.ofFn (Function.update m i b)) false=
      Function.update (prepared x (List.ofFn m) false) (maskSite x.length i) (rail b) := by
  funext j
  by_cases eq : j=maskSite x.length i
  · subst j; simp [at_mask]
  · rw [Function.update_of_ne eq]
    have away : j.val≠x.length+1+i.val := fun h=>eq (Fin.ext h)
    have marks:=mark_away x m i b j.val away
    simp only [prepared,VerifierProjectionLine.initial,zip,paired,Verification.loadPair,marks]

end
end PhysicalPnp.VerifierMaskSlotPreparation
