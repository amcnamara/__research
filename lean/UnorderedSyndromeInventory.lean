import Std

/-! Each row indexes one common affine function, including its constant.
The candidate requests `want` copies and the written system has `haveCopies`.
No ordering or injective map between tensor indices and forms is assumed. -/

namespace UnorderedSyndromeInventory

structure Group (α : Type) where
  key : α
  want : Nat
  haveCopies : Nat

variable {α : Type}

def weight (groups : List (Group α)) (n : Group α → Nat) (f : α → Bool) : Nat :=
  (groups.map fun a => if f a.key then n a else 0).sum

def deficit (groups : List (Group α)) : Nat :=
  (groups.map fun a => a.want - a.haveCopies).sum

theorem pay (groups : List (Group α)) (f : α → Bool) :
    weight groups Group.want f ≤ weight groups Group.haveCopies f + deficit groups := by
  induction groups with
  | nil => simp [weight, deficit]
  | cons a tail ih =>
    unfold weight deficit at *
    cases e : f a.key <;> simp only [List.map_cons, List.sum_cons, e] <;> simp <;> omega

theorem short (groups : List (Group α)) (f : α → Bool) (kb d : Nat)
    (size : 0 < kb) (padding : 128*d ≤ kb) (near : 32*deficit groups ≤ kb)
    (light : 8*weight groups Group.haveCopies f ≤ kb + 8*d) :
    2*128^3*weight groups Group.want f < 3*63^3*kb := by
  have := pay groups f
  omega

theorem distance (groups : List (Group α)) (f g : α → Bool) :
    weight groups Group.haveCopies (fun a => f a ^^ g a) ≤
      weight groups Group.haveCopies f + weight groups Group.haveCopies g := by
  induction groups with
  | nil => simp [weight]
  | cons a tail ih =>
    unfold weight at *
    simp at ih
    cases e : f a.key <;> cases h : g a.key <;>
      simp only [List.map_cons, List.sum_cons, e, h] <;> simp <;> omega

/-- The large distance hypothesis must hold on the retained groups themselves. -/
theorem unique (groups : List (Group α)) (f g : α → Bool) (p : α) (t : Nat)
    (far : f p ≠ g p → 2*t < weight groups Group.haveCopies (fun a => f a ^^ g a))
    (first : weight groups Group.haveCopies f ≤ t)
    (second : weight groups Group.haveCopies g ≤ t) :
    f p = g p := by
  apply Decidable.byContradiction
  intro h
  have large := far h
  have small := distance groups f g
  omega

#print axioms pay
#print axioms short
#print axioms distance
#print axioms unique

end UnorderedSyndromeInventory
