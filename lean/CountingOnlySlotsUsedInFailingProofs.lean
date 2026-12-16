import CompactFusionMasks

/-!
A union of accepting proofs need not be a circuit with its original
operations. Only one input of a visited OR may ever be taken.
Slots on the left and on the right are counted separately, but a single
slot used by many proofs is paid for just once.
-/

namespace CompactFusion.ProofSlots

open Finset

variable {I : Type*} [DecidableEq I]

/-- Left and right give the gates at which the corresponding input is
taken. The functions send those gates to the two original predecessors.
A source uses neither slot. -/
structure Used (left right : I → I) where
  src : Finset I
  l : Finset I
  r : Finset I
  terminal : Disjoint src (l ∪ r)
  closedL : ∀ i ∈ l, left i ∈ src ∪ (l ∪ r)
  closedR : ∀ i ∈ r, right i ∈ src ∪ (l ∪ r)

variable {left right : I → I}

namespace Used

def verts (U : Used left right) := U.src ∪ (U.l ∪ U.r)
def binary (U : Used left right) := U.l ∩ U.r

theorem tally (U : Used left right) :
    U.verts.card + U.binary.card = U.src.card + U.l.card + U.r.card := by
  unfold verts binary
  rw [card_union_of_disjoint U.terminal]
  have := card_union_add_card_inter U.l U.r
  omega

/-- Every new vertex and every fragment endpoint needs a delivery to
some slot outside the fragments, except possibly the output itself.
The result pays even for the sources absent from the fragments. -/
theorem price (U W : Used left right) (out : I) (E : Finset I)
    (hs : U.src ⊆ W.src) (hl : U.l ⊆ W.l) (hr : U.r ⊆ W.r)
    (ends : E ⊆ U.verts)
    (noLeft : ∀ i ∈ U.l, left i ∉ E)
    (noRight : ∀ i ∈ U.r, right i ∉ E)
    (reach : ∀ i ∈ W.verts,
      i = out ∨ (∃ j ∈ W.l, left j = i) ∨ (∃ j ∈ W.r, right j = i)) :
    U.binary.card + E.card + (W.src \ U.src).card ≤ W.binary.card + 1 := by
  have hv : U.verts ⊆ W.verts := union_subset_union hs (union_subset_union hl hr)
  have dis : Disjoint (W.verts \ U.verts) E :=
    disjoint_sdiff_self_left.mono_right ends
  have cover : (W.verts \ U.verts) ∪ E ⊆
      insert out (((W.l \ U.l).image left) ∪ ((W.r \ U.r).image right)) := by
    intro i hi
    have wi : i ∈ W.verts := by
      rcases mem_union.mp hi with h|h
      · exact (mem_sdiff.mp h).1
      · exact hv (ends h)
    have old : i ∈ U.verts → i ∉ E → False := by
      intro u e
      exact (mem_union.mp hi).elim (fun h => (mem_sdiff.mp h).2 u) e
    rcases reach i wi with eq|⟨j,h,rfl⟩|⟨j,h,rfl⟩
    · exact mem_insert.mpr (.inl eq)
    · have n : j ∉ U.l := fun hj => old (U.closedL j hj) (noLeft j hj)
      exact mem_insert.mpr (.inr (mem_union_left _ (mem_image_of_mem left
        (mem_sdiff.mpr ⟨h, n⟩))))
    · have n : j ∉ U.r := fun hj => old (U.closedR j hj) (noRight j hj)
      exact mem_insert.mpr (.inr (mem_union_right _ (mem_image_of_mem right
        (mem_sdiff.mpr ⟨h, n⟩))))
  have cost : ((W.verts \ U.verts) ∪ E).card ≤
      (W.l \ U.l).card + (W.r \ U.r).card + 1 :=
    (card_le_card cover).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)) _))
  rw [card_union_of_disjoint dis] at cost
  have dv := card_sdiff_add_card_eq_card hv
  have ds := card_sdiff_add_card_eq_card hs
  have dl := card_sdiff_add_card_eq_card hl
  have dr := card_sdiff_add_card_eq_card hr
  have u := tally U
  have w := tally W
  omega

end Used

#print axioms Used.price

end CompactFusion.ProofSlots
