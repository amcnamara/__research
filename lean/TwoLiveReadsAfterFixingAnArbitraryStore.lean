import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Push
import Mathlib.Tactic.Linarith

/-! Fix all but an arbitrary subset of a binary store at an arbitrary word.
All first pairs that can survive, over every such restriction at this word,
have a common small bank. No independence of the storage bits is used. -/
namespace TwoLiveReads

inductive Reader (α : Type*) where
  | leaf (b : Bool)
  | node (i : α) (child : Bool → Reader α)

namespace Reader

variable {α : Type*} [DecidableEq α]

def depth : Reader α → ℕ
  | .leaf _ => 0
  | .node _ t => 1 + max (depth (t false)) (depth (t true))

def path (x : α → Bool) : Reader α → Finset α
  | .leaf _ => ∅
  | .node i t => insert i (path x (t (x i)))

def bank (x : α → Bool) : Reader α → Finset (α × α)
  | .leaf _ => ∅
  | .node i t =>
    bank x (t (x i)) ∪ (path x (t false) ∪ path x (t true)).image (Prod.mk i)

def restrict (x : α → Bool) (s : Finset α) : Reader α → Reader α
  | .leaf v => .leaf v
  | .node i t => if i ∈ s then .node i (fun b => restrict x s (t b))
    else restrict x s (t (x i))

omit [DecidableEq α] in
theorem depthChild (t : Bool → Reader α) (b : Bool) :
    depth (t b) ≤ max (depth (t false)) (depth (t true)) := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem pathBound (x : α → Bool) (r : Reader α) :
    (path x r).card ≤ depth r := by
  induction r with
  | leaf => simp [path, depth]
  | node i t ih =>
    rw [path, depth]
    exact (Finset.card_insert_le _ _).trans (by
      have h := (ih (x i)).trans (depthChild t (x i))
      omega)

theorem bankBound (x : α → Bool) (r : Reader α) :
    (bank x r).card ≤ depth r ^ 2 := by
  induction r with
  | leaf => simp [bank, depth]
  | node i t ih =>
    rw [bank, depth]
    have h := Nat.pow_le_pow_left (depthChild t (x i)) 2
    have a := (pathBound x (t false)).trans (depthChild t false)
    have b := (pathBound x (t true)).trans (depthChild t true)
    refine (Finset.card_union_le _ _).trans ?_
    refine (Nat.add_le_add ((ih (x i)).trans h)
      (Finset.card_image_le.trans (Finset.card_union_le _ _))).trans ?_
    nlinarith

theorem first (x : α → Bool) (s : Finset α) (r : Reader α)
    {i : α} {u : Bool → Reader α} (e : restrict x s r = .node i u) :
    i ∈ s ∧ i ∈ path x r := by
  induction r with
  | leaf => simp [restrict] at e
  | node j t ih =>
    rw [restrict] at e
    split at e
    · rename_i h
      cases e
      exact ⟨h, Finset.mem_insert_self _ _⟩
    · obtain ⟨a, b⟩ := ih (x j) e
      exact ⟨a, Finset.mem_insert_of_mem b⟩

theorem firstPair (x : α → Bool) (s : Finset α) (r : Reader α)
    {i j : α} {u v : Bool → Reader α} (b : Bool)
    (e : restrict x s r = .node i u) (f : u b = .node j v) :
    i ∈ s ∧ j ∈ s ∧ (i,j) ∈ bank x r := by
  induction r with
  | leaf => simp [restrict] at e
  | node a t ih =>
    rw [restrict] at e
    split at e
    · rename_i h
      cases e
      obtain ⟨hj, hp⟩ := first x s (t b) f
      refine ⟨h, hj, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)⟩
      cases b
      · exact Finset.mem_union_left _ hp
      · exact Finset.mem_union_right _ hp
    · obtain ⟨hi, hj, hp⟩ := ih (x a) e
      exact ⟨hi, hj, Finset.mem_union_left _ hp⟩

#print axioms bankBound
#print axioms firstPair
end Reader

open Finset

/-- Bound the number of nonzero rows in a subspace by the number of
pivot columns times the column support bound. The subspace may have
been picked from earlier rows. -/
theorem dependentRows {α β R : Type*} [Zero R] [DecidableEq α]
    (rows : α → β → R) (U : Set (β → R)) (p : Finset β)
    (piv : ∀ u ∈ U, (∀ i ∈ p, u i = 0) → u = 0)
    (live : Finset α) (t : ℕ)
    (nz : ∀ a ∈ live, rows a ∈ U ∧ rows a ≠ 0)
    (col : β → Finset α) (hc : ∀ i, (col i).card ≤ t)
    (hit : ∀ a i, rows a i ≠ 0 → a ∈ col i) :
    live.card ≤ p.card * t := by
  classical
  have sub : live ⊆ p.biUnion col := by
    intro a ha
    have hx : ¬ ∀ i ∈ p, rows a i = 0 :=
      fun e => (nz a ha).2 (piv _ (nz a ha).1 e)
    push_neg at hx
    obtain ⟨i, hi, h⟩ := hx
    exact mem_biUnion.mpr ⟨i, hi, hit a i h⟩
  refine (card_le_card sub).trans ?_
  refine (card_biUnion_le.trans (sum_le_sum fun i _ => hc i)).trans ?_
  simp

#print axioms dependentRows
end TwoLiveReads
