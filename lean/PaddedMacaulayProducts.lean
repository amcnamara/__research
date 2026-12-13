import Std

/- A variable is some i and none is a padding unit.  The projection need
   only be defined at one length. Extend it by a fixed constant elsewhere. -/
namespace PaddedMacaulayProducts

variable {α β : Type} (f : List (Option α) → β)
  (swap : ∀ p x y t, f (p ++ x :: y :: t) = f (p ++ y :: x :: t))
  (dup : ∀ p x t, f (p ++ some x :: some x :: t) = f (p ++ some x :: none :: t))

include swap in
theorem exchange {l r : List (Option α)} (h : l.Perm r) (p : List (Option α)) :
    f (p ++ l) = f (p ++ r) := by
  induction h generalizing p with
  | nil => rfl
  | cons x _ ih =>
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using ih (p ++ [x])
  | swap x y t => exact swap p y x t
  | trans _ _ a b => exact (a p).trans (b p)

include swap dup in
theorem eraseDuplicate (p t : List (Option α)) (x : α) (h : some x ∈ p) :
    f (p ++ some x :: t) = f (p ++ none :: t) := by
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp h
  simp only [List.append_assoc, List.cons_append]
  have shift (b : Option α) :
      f (u ++ some x :: (v ++ b :: t)) = f (u ++ some x :: b :: (v ++ t)) := by
    have rel : (v ++ b :: t).Perm (b :: (v ++ t)) := List.perm_middle
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      exchange f swap rel (u ++ [some x])
  rw [shift (some x), shift none, dup]

include swap dup in
theorem pad (p l : List (Option α)) (h : ∀ a, some a ∈ l → some a ∈ p) :
    f (p ++ l) = f (p ++ List.replicate l.length none) := by
  induction l generalizing p with
  | nil => rfl
  | cons x l ih =>
    have step : f (p ++ x :: l) = f (p ++ none :: l) := by
      cases x with
      | none => rfl
      | some a => exact eraseDuplicate f swap dup p l a (h a (.head _))
    rw [step, List.length_cons, List.replicate_succ]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      ih (p ++ [none]) (fun a ha => List.mem_append.mpr (.inl (h a (.tail _ ha))))

private theorem split [DecidableEq α] (p l : List (Option α)) :
    (∃ a, some a ∈ l ∧ some a ∉ p) ∨ (∀ a, some a ∈ l → some a ∈ p) := by
  induction l with
  | nil => exact .inr fun _ h => nomatch h
  | cons x t ih =>
    cases ih with
    | inl found =>
      obtain ⟨a,ha,no⟩ := found
      exact .inl ⟨a,.tail _ ha,no⟩
    | inr old =>
      cases x with
      | none =>
        right
        intro a ha
        exact old a ((List.mem_cons.mp ha).resolve_left (by intro h; cases h))
      | some b =>
        if h : some b ∈ p then
          right
          intro a ha
          exact (List.mem_cons.mp ha).elim (fun eq => eq.symm ▸ h) (old a)
        else
          exact .inl ⟨b,.head _,h⟩

include swap dup in
theorem compare [DecidableEq α] (k : Nat) (p l r : List (Option α)) (hl : l.length = k)
    (hr : r.length = k)
    (support : ∀ a, some a ∈ p ++ l ↔ some a ∈ p ++ r) :
    f (p ++ l) = f (p ++ r) := by
  induction k generalizing p l r with
  | zero =>
    rw [List.length_eq_zero_iff.mp hl, List.length_eq_zero_iff.mp hr]
  | succ k ih =>
    rcases split p l with h | hp
    · obtain ⟨a,ha,hp⟩ := h
      have hb : some a ∈ r :=
        (List.mem_append.mp ((support a).mp (List.mem_append.mpr (.inr ha)))).resolve_left hp
      obtain ⟨s,t,rfl⟩ := List.mem_iff_append.mp ha
      obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hb
      have L : (s ++ some a :: t).Perm (some a :: (s ++ t)) := List.perm_middle
      have R : (u ++ some a :: v).Perm (some a :: (u ++ v)) := List.perm_middle
      rw [exchange f swap L p, exchange f swap R p,
          List.append_cons p (some a) (s ++ t), List.append_cons p (some a) (u ++ v)]
      apply ih
      · exact Nat.succ.inj (L.length_eq.symm.trans hl)
      · exact Nat.succ.inj (R.length_eq.symm.trans hr)
      · intro x
        rw [← List.append_cons p (some a) (s ++ t), ← List.append_cons p (some a) (u ++ v)]
        exact (L.append_left p).mem_iff.symm.trans
          ((support x).trans (R.append_left p).mem_iff)
    · have hq : ∀ a, some a ∈ r → some a ∈ p := by
        intro a ha
        exact (List.mem_append.mp ((support a).mpr
          (List.mem_append.mpr (.inr ha)))).elim id (hp a)
      rw [pad f swap dup p l hp, pad f swap dup p r hq, hl, hr]

include swap dup in
theorem sameProduct [DecidableEq α] {l r : List (Option α)} (size : l.length = r.length)
    (support : ∀ a, some a ∈ l ↔ some a ∈ r) : f l = f r := by
  exact compare f swap dup _ [] l r size rfl support

#print axioms exchange
#print axioms eraseDuplicate
#print axioms pad
#print axioms compare
#print axioms sameProduct

end PaddedMacaulayProducts
