import CompactFusionMasks
import Mathlib.Data.Finset.Powerset

/-! A common affine condition stops any collection of gates on a proof.
Once only upward literals remain, the same proof works above its input
in the same cell. A weight upper bound then separates every subset of
the zero coordinates on which weight was tested. -/
namespace CompactFusion.WeightTest
open Finset

variable {I P A : Type*} [DecidableEq P] [AddCommGroup A]

def charge (c : P → A) (x : Finset P) : A := ∑ i ∈ x, c i

/-- The predicate allows stopping at any name true on the whole cell.
The source constructor is even allowed for arbitrary monotone sources. -/
inductive Stopped (D : DAG I (Finset P)) (x : Finset P) (c : P → A) : I → Prop
| cut {g} (fixed : ∀ y, charge c y = charge c x → D.val g y) : Stopped D x c g
| source {g} (src : D.node g = .source)
    (up : ∀ y, x ⊆ y → D.val g y) : Stopped D x c g
| meet {g h k} (gate : D.node g = .meet h k)
    (a : Stopped D x c h) (b : Stopped D x c k) : Stopped D x c g
| left {g h k} (gate : D.node g = .join h k)
    (a : Stopped D x c h) : Stopped D x c g
| right {g h k} (gate : D.node g = .join h k)
    (b : Stopped D x c k) : Stopped D x c g

variable {D : DAG I (Finset P)} {x : Finset P} {c : P → A} {g : I}

omit [DecidableEq P] in
theorem Stopped.replay (t : Stopped D x c g) {y : Finset P}
    (up : x ⊆ y) (same : charge c y = charge c x) : D.val g y := by
  induction t with
  | cut fixed => exact fixed y same
  | source _ pos => exact pos y up
  | meet gate _ _ l r => exact ((D.andGate gate).2.2 y).mpr ⟨l,r⟩
  | left gate _ l => exact ((D.orGate gate).2.2 y).mpr (.inl l)
  | right gate _ r => exact ((D.orGate gate).2.2 y).mpr (.inr r)

theorem Stopped.independent (t : Stopped D x c g) {Z : Finset P}
    (zeros : Disjoint x Z)
    (limit : ∀ y, x ⊆ y → D.val g y → Disjoint y Z)
    (b : Finset P) (inside : b ⊆ Z) (free : charge c b = 0) : b = ∅ := by
  have dis := Disjoint.mono_right inside zeros
  have up : x ⊆ x ∪ b := subset_union_left
  have same : charge c (x ∪ b) = charge c x := by
    unfold charge at *
    rw [sum_union dis,free,add_zero]
  have closed := limit _ up (t.replay up same)
  exact eq_empty_iff_forall_not_mem.mpr fun i hi =>
    disjoint_left.mp closed (mem_union_right _ hi) (inside hi)

theorem weight_limit {T : Finset P}
    (limit : ∀ y, D.val g y → (y ∩ T).card ≤ (x ∩ T).card)
    (y : Finset P) (up : x ⊆ y) (hit : D.val g y) :
    Disjoint y (T \ x) := by
  have sub : x ∩ T ⊆ y ∩ T := inter_subset_inter up (Subset.refl _)
  have eq := eq_of_subset_of_card_le sub (limit y hit)
  refine disjoint_left.mpr (fun i hi zi => ?_)
  have v : i ∈ x ∩ T := by rw [eq]; exact mem_inter.mpr ⟨hi,(mem_sdiff.mp zi).1⟩
  exact (mem_sdiff.mp zi).2 (mem_inter.mp v).1

/-- No two subsets give the same sum. Compare MixedCrossReach.oddCount,
which uses just one- and three-element subsets under a local girth bound. -/
theorem Stopped.price [DecidableEq A] (t : Stopped D x c g) {T : Finset P}
    (twice : ∀ a : A, a+a = 0)
    (limit : ∀ y, D.val g y → (y ∩ T).card ≤ (x ∩ T).card) :
    ((T \ x).powerset.image (charge c)).card = 2 ^ (T \ x).card := by
  have nz := t.independent (Z := T \ x)
    (disjoint_left.mpr (fun _ a h => (mem_sdiff.mp h).2 a)) (weight_limit limit)
  rw [card_image_iff.mpr,card_powerset]
  intro U hu V hv same
  have hU := mem_powerset.mp hu
  have hV := mem_powerset.mp hv
  have cancel : (∑ i ∈ U \ V, c i) = ∑ i ∈ V \ U, c i :=
    sum_sdiff_eq_sum_sdiff_iff.mpr same
  have dis : Disjoint (U \ V) (V \ U) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have empty : (U \ V) ∪ (V \ U) = ∅ := by
    apply nz _ (union_subset (Subset.trans sdiff_subset hU) (Subset.trans sdiff_subset hV))
    unfold charge
    rw [sum_union dis, cancel, twice]
  apply Subset.antisymm
  · intro i hi
    by_contra hn
    have w := mem_union_left (V \ U) (mem_sdiff.mpr ⟨hi,hn⟩)
    rw [empty] at w
    simp at w
  · intro i hi
    by_contra hn
    have w : i ∈ (U \ V) ∪ (V \ U) := mem_union.mpr (.inr (mem_sdiff.mpr ⟨hi, hn⟩))
    rw [empty] at w
    simp at w

end CompactFusion.WeightTest

#print axioms CompactFusion.WeightTest.Stopped.replay
#print axioms CompactFusion.WeightTest.Stopped.price
