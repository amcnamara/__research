import ChangingALiteralInEveryVisitedFailedProof
import Mathlib.Data.Finset.Card

/-! Apply the literal split repeatedly, keeping the answers to the
selected raw bits. Branches need not select the same failed proof.
The cost is in distinct backing inputs, even when many answer histories
or several helper labels use the same input. -/
namespace CompactFusion.LocalSplit
open Finset
open scoped Classical

variable {I P T : Type*} {D : DAG I (Word P)} {no : Word P → Prop}

structure Strategy (T : Type*) (D : DAG I (Word P)) (no : Word P → Prop) where
  room : T → ℕ
  rows : T → Finset (Word P)
  nonempty : ∀ t, (rows t).Nonempty
  real : ∀ t z, z ∈ rows t → no z
  view : ∀ t, 0 < room t → View D no
  proof : ∀ t h, ∃ g R, Visit D (base (view t h)) R g ∧ ∀ z, no z → ¬D.val g z
  ask : ∀ t h p b, (view t h).bit p b →
    ∃ u, room t ≤ room u + 1 ∧ rows u ⊆ rows t ∧ ∀ z ∈ rows u, z p ↔ b

theorem Strategy.count (A : Strategy T D no) (lit : signed D) (k : ℕ) :
    ∀ t, k ≤ A.room t → 2 ^ k ≤ (A.rows t).card := by
  induction k with
  | zero =>
    intro t _
    exact card_pos.mpr (A.nonempty t)
  | succ k ih =>
    intro t cap
    have h : 0 < A.room t := by omega
    obtain ⟨g,R,tree,dead⟩ := A.proof t h
    obtain ⟨_,p,_,_,_,left,right⟩ := branch _ lit tree dead
    obtain ⟨l,cl,sl,nl⟩ := A.ask t h p False left
    obtain ⟨r,cr,sr,pr⟩ := A.ask t h p True right
    have dis : Disjoint (A.rows l) (A.rows r) :=
      disjoint_left.mpr fun z a b => (nl z a).mp ((pr z b).mpr trivial)
    have size := card_le_card (union_subset sl sr)
    rw [card_union_of_disjoint dis] at size
    rw [pow_succ]
    have ll := ih l (by omega)
    have rr := ih r (by omega)
    omega

theorem Strategy.pay (A : Strategy T D no) (lit : signed D) (t : T)
    (pool : Finset (Word P)) (used : ∀ z ∈ A.rows t, no z → z ∈ pool) :
    2 ^ A.room t ≤ pool.card :=
  (A.count lit _ t le_rfl).trans
    (card_le_card (fun z hz => used z hz (A.real t z hz)))

end CompactFusion.LocalSplit

#print axioms CompactFusion.LocalSplit.Strategy.pay
