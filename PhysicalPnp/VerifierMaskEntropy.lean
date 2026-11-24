import PhysicalPnp.VerifierMaskMultiplicity
import PhysicalPnp.VerifierProjectionLineFiber

/-! Count genuinely prepared accepting physical configurations. The public
file is held fixed; the only varying initialization is its private mask. -/
namespace PhysicalPnp.VerifierMaskEntropy

open VerifierMaskSlots (candidates mem_iff count_bound)
open VerifierProjectionLine (Masks Fiber fiberEquiv)

private def bits (x w : Word) (len : w.length=x.length) (i : Fin x.length) : Bool := w[i.val]'(by rw [len]; exact i.isLt)

private theorem of_bits (x w : Word) (len : w.length=x.length) : List.ofFn (bits x w len)=w := by
  apply List.ext_getElem
  · simpa using len.symm
  · intro i _ _; simp [bits]

private def equivMasks (x : Word) : (candidates x).toFinset ≃ Masks x true where
  toFun w := by
    have ok := (mem_iff x w.val).mp (List.mem_toFinset.mp w.property)
    have len := ((BinarySATMembership.accepts_iff x _).mp ok).1
    exact ⟨bits x w.val len,by rwa [of_bits]⟩
  invFun m := ⟨List.ofFn m.val,List.mem_toFinset.mpr ((mem_iff x _).mpr m.property)⟩
  left_inv w := Subtype.ext (of_bits x w.val ((BinarySATMembership.accepts_iff x w.val).mp ((mem_iff x w.val).mp (List.mem_toFinset.mp w.property))).1)
  right_inv m := by apply Subtype.ext; funext i; simp [bits]

theorem card_masks (x : Word) : Nat.card (Masks x true)=(candidates x).length := by
  rw [←Nat.card_congr (equivMasks x),Nat.card_eq_fintype_card,Fintype.card_coe,List.toFinset_card_of_nodup (VerifierMaskSlots.candidates_nodup x)]

theorem card_fiber (x : Word) : Nat.card (Fiber x true)=(candidates x).length :=
  (Nat.card_congr (fiberEquiv x true)).symm.trans (card_masks x)

theorem entropy_bound (x : Word) : Nat.card (Fiber x true)≤2^(x.length/3) := (card_fiber x).trans_le (count_bound x)

theorem repeated (k : ℕ) : Nat.card (Fiber (VerifierMaskMultiplicity.file k) true)+1=2^k := by
  rw [card_fiber,VerifierMaskMultiplicity.count_file]

end PhysicalPnp.VerifierMaskEntropy
