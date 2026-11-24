import PhysicalPnp.VerifierMaskPropagationWork
import PhysicalPnp.VerifierMaskRigidity

/-! Recover a raw accepting mask by syntactic unit propagation whenever
there is exactly one physical preparation compatible with acceptance. -/
namespace PhysicalPnp.VerifierMaskSingletonReader

open Std.Sat VerifierMaskPropagation

def recover (x : Word) : Option Word := do
  let F ← HistoryCNF.parse x
  let selected ← solve F
  return VerifierMaskRigidity.fullMask x (valuation selected)

theorem sound (x w : Word) (h : recover x=some w) : BinarySATVerifier.accepts x w=true := by
  cases parsed : HistoryCNF.parse x with
  | none => simp [recover,parsed] at h
  | some F =>
    cases found : solve F with
    | none => simp [recover,parsed,found] at h
    | some ls =>
      have eq : VerifierMaskRigidity.fullMask x (valuation ls)=w := by simpa [recover,parsed,found] using h
      exact eq ▸ VerifierMaskRigidity.fullMask_accepts x F parsed (valuation ls) (VerifierMaskPropagation.sound found)

theorem parsed_of_positive (x : Word) (pos : 0 < Nat.card (VerifierProjectionLine.Fiber x true)) :
    ∃ F : CNF ℕ, HistoryCNF.parse x=some F ∧ ∃ a, F.eval a=true := by
  rw [VerifierMaskEntropy.card_fiber] at pos
  obtain ⟨w,mem⟩ := List.length_pos_iff_exists_mem.mp pos
  apply (HistoryCNF.binarySATLanguage_correct x).mp
  exact (BinarySATGrammar.sat_iff x).mpr ⟨w,(BinarySATMembership.accepts_iff x w).mp ((VerifierMaskSlots.mem_iff x w).mp mem)⟩

theorem recovers_singleton (x : Word) (h : Nat.card (VerifierProjectionLine.Fiber x true)=1) :
    ∃ w, recover x=some w ∧ BinarySATVerifier.accepts x w=true := by
  obtain ⟨F,parsed,v,hv⟩ := parsed_of_positive x (by omega)
  obtain ⟨_,one,unique⟩ := VerifierMaskRigidity.singleton x F parsed h
  obtain ⟨ls,found,_⟩ := solves_rigid (v:=v) ⟨one v hv,fun u hu => unique u v hu hv⟩
  have ok : recover x = some (VerifierMaskRigidity.fullMask x (valuation ls)) := by simp [recover,parsed,found]
  exact ⟨_,ok,sound _ _ ok⟩

end PhysicalPnp.VerifierMaskSingletonReader
