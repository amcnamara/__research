import PhysicalPnp.VerifierProjectionLine
import PhysicalPnp.FixedSearchMaskReadout

/-! The public port reports the original file and one verdict.
Physical output fibers are restricted to states reached from the stated
loader with blank auxiliary cells. They retain exactly one state per
corresponding private mask, including distinct masks with the same verdict. -/
namespace PhysicalPnp.VerifierProjectionLine

open ReversibleLine
open BinarySATMembership (verifier)
open private paired wall zip from PhysicalPnp.VerifierProjectionLine

attribute [local irreducible] BinarySATMembership.verifier

def keySite (n : ℕ) (i : Fin n) : Fin (slots n) :=
  ⟨i.val,by have h:=i.isLt; unfold slots space firstFresh; omega⟩

def maskSite (n : ℕ) (i : Fin n) : Fin (slots n) :=
  ⟨n+1+i.val,by have h:=i.isLt; unfold slots space firstFresh; omega⟩

private def bit : Mark→Bool | .bit b=>b | _=>false

noncomputable def key {n : ℕ} (c : Config n) : Word :=
  List.ofFn (fun i : Fin n=>bit (c (keySite n i)).1)

noncomputable def expose {n : ℕ} (c : Config n) : Word×Bool :=
  (key c,verifier.device.read (c (origin n)).2.value)

theorem key_final (x w : Word) : key (final x w)=x := by
  have sites (i : Fin x.length) : bit ((final x w (keySite _ i)).1)=x[i.val] := by
    rw [public_unchanged]
    exact congrArg bit (HistoryBoundaryNative.input_mark x [] i)
  apply List.ext_getElem
  · simp [key]
  · intro j h hj
    simpa [key] using sites ⟨j,hj⟩

theorem exposed (x w : Word) : expose (final x w)=(x,read x w) :=
  Prod.ext (key_final x w) rfl

private def privateBit {a : ℕ} : Symbol a→Bool | .inl (.bit b)=>b | _=>false

/-- Restore the whole line before reading the originally private port. -/
noncomputable def recover {n : ℕ} (c : Config n) : Fin n→Bool :=
  fun i=>privateBit (((evolution n).symm c (maskSite n i)).2.value.1.1)

theorem recover_word (x : Word) (m : Fin x.length→Bool) : recover (final x (List.ofFn m))=m := by
  funext i
  change privateBit (((evolution x.length).symm (final x (List.ofFn m)) (maskSite _ i)).2.value.1.1)=_
  rw [undo]
  change privateBit (Sum.inl (layout x (List.ofFn m) (↑(x.length+1+i.val):ℤ)) : Symbol verifier.workSymbols)=_
  rw [HistoryBoundaryNative.past_input x _ _ (by omega)]
  simp [privateBit,List.getElem?_map,List.getElem?_ofFn,i.isLt]

theorem genuine_injective (x : Word) : Function.Injective (fun m : Fin x.length→Bool=>final x (List.ofFn m)) := by
  intro m l eq
  simpa only [recover_word] using congrArg recover eq

theorem all_ones_false (x : Word) : read x (List.replicate x.length true)=false := by
  rw [read_eq _ _ (by simp)]
  apply Bool.eq_false_iff.mpr
  intro yes
  have framing := FixedSearchNative.framing_bit _ _ yes
  cases x <;> simp [FixedSearchNative.firstZero] at framing

theorem image_iff (x : Word) (out : Bool) :
    (∃w : Word,w.length=x.length ∧ expose (final x w)=(x,out)) ↔
      out=false ∨ HistoryCNF.binarySATLanguage x=true := by
  simp only [exposed,Prod.mk.injEq,true_and]
  cases out with
  | false => exact ⟨fun _=>Or.inl rfl,fun _=>⟨_,List.length_replicate,all_ones_false x⟩⟩
  | true => simpa using fiber_iff x

def Prepared (x : Word) (c : Config x.length) : Prop := ∃m : Fin x.length→Bool,final x (List.ofFn m)=c

abbrev Masks (x : Word) (b : Bool) := {m : Fin x.length→Bool // BinarySATVerifier.accepts x (List.ofFn m)=b}
abbrev Fiber (x : Word) (b : Bool) := {c : Config x.length // Prepared x c ∧ expose c=(x,b)}

noncomputable def fiberEquiv (x : Word) (b : Bool) : Masks x b ≃ Fiber x b where
  toFun m := ⟨final x (List.ofFn m.val),⟨m.val,rfl⟩,by
    rw [exposed,read_eq _ _ (by simp),m.property]⟩
  invFun c := ⟨recover c.val,by
    obtain ⟨⟨m,hm⟩,flag⟩ := c.property
    rw [←hm,recover_word]
    rw [←hm,exposed,read_eq _ _ (by simp)] at flag
    exact congrArg Prod.snd flag⟩
  left_inv m := Subtype.ext (recover_word _ _)
  right_inv c := by
    apply Subtype.ext
    obtain ⟨m,hm⟩ := c.property.1
    change final x (List.ofFn (recover c.val))=c.val
    rw [←hm,recover_word]

end PhysicalPnp.VerifierProjectionLine
