import SafeFindScan

namespace SafeFind.Stacks
open Bound

def unpack (i : Port) : Cmd :=
  .spin i (.read i (.put .data true) (.put .data false))

def saved (w l : Bits) := pile w (false::l)

private theorem left_general (w z l r : Bits) (e : Memory) (n : ℕ)
    (h : Runs (unpack .left) (w++z,l,r) e n) :
    Runs (unpack .left) (z,pile w l,r) e (3*w.length+n) := by
  induction w generalizing l n with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using h
  | cons b w ih =>
    have head : Runs (unpack .left) (w++z,true::b::l,r) e (2+n+1) := by
      cases b
      · exact more (i:=.left) (zero .left _ (record .data false (w++z,l,r))) h
      · exact more (i:=.left) (one .left _ (record .data true (w++z,l,r))) h
    exact (ih _ _ head).slow (by rw [List.length_cons]; omega)

theorem unleft (w z l r : Bits) :
    Runs (unpack .left) (z,saved w l,r) (w++z,l,r) (3*w.length+1) :=
  left_general w z (false::l) r _ 1 (stop .left _ (w++z,l,r))

private theorem right_general (w z l r : Bits) (e : Memory) (n : ℕ)
    (h : Runs (unpack .right) (w++z,l,r) e n) :
    Runs (unpack .right) (z,l,pile w r) e (3*w.length+n) := by
  induction w generalizing r n with
  | nil => simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add] using h
  | cons b w ih =>
    have head : Runs (unpack .right) (w++z,l,true::b::r) e (2+n+1) := by
      cases b
      · exact more (i:=.right) (zero .right _ (record .data false (w++z,l,r))) h
      · exact more (i:=.right) (one .right _ (record .data true (w++z,l,r))) h
    exact (ih _ _ head).slow (by rw [List.length_cons]; omega)

theorem unright (w z l r : Bits) :
    Runs (unpack .right) (z,l,saved w r) (w++z,l,r) (3*w.length+1) :=
  right_general w z l (false::r) _ 1 (stop .right _ (w++z,l,r))


variable {X : Type} [Wire X]

theorem discard (A : Type) [Wire A] : ∃ c : Cmd, ∃ t : Bound, ∀ (x : A) (z l r : Bits),
    Runs c (serialize x++z,l,r) (z,l,r) (t.eval (wt x)) := by
  obtain ⟨c,k,h⟩ := scanner (X:=A) false false
  obtain ⟨s,f⟩ := lengthBound A
  refine ⟨c,fix k * (s+1),fun x z l r => (h x z l r).slow ?_⟩
  exact Nat.mul_le_mul_left k (Nat.succ_le_succ (f _))

theorem stash_left (A : Type) [Wire A] : ∃ c : Cmd, ∃ t : Bound, ∀ (x : A) (z l r : Bits),
    Runs c (serialize x++z,l,r) (z,saved (serialize x) l,r)
      (t.eval (wt x)) := by
  obtain ⟨c,k,h⟩ := scanner (X:=A) true false
  obtain ⟨s,f⟩ := lengthBound A
  refine ⟨.seq (.put .left false) c,fix k * (s+1)+4,?_⟩
  intro x z l r
  have step := h x z (false::l) r
  apply ((record .left false _).thenDo step).slow
  have e := Nat.mul_le_mul_left k (Nat.add_le_add_right (f x) 1)
  change _ ≤ k*(s.eval (wt x)+1)+4
  omega

theorem stash_right (A : Type) [Wire A] : ∃ c : Cmd, ∃ t : Bound, ∀ (x : A) (z l r : Bits),
    Runs c (serialize x++z,l,r) (z,l,saved (serialize x) r)
      (t.eval (wt x)) := by
  obtain ⟨c,k,h⟩ := scanner (X:=A) false true
  obtain ⟨s,f⟩ := lengthBound A
  refine ⟨.seq (.put .right false) c,fix k * (s+1)+4,?_⟩
  intro x z l r
  have step := h x z l (false::r)
  apply ((record .right false _).thenDo step).slow
  have e := Nat.mul_le_mul_left k (Nat.add_le_add_right (f x) 1)
  change _ ≤ k*(s.eval (wt x)+1)+4
  omega

theorem stash_both (A : Type) [Wire A] : ∃ c : Cmd, ∃ t : Bound, ∀ (x : A) (z l r : Bits),
    Runs c (serialize x++z,l,r) (z,saved (serialize x) l,saved (serialize x) r)
      (t.eval (wt x)) := by
  obtain ⟨c,k,h⟩ := scanner (X:=A) true true
  obtain ⟨s,f⟩ := lengthBound A
  refine ⟨.seq (.seq (.put .left false) (.put .right false)) c,fix k * (s+1)+4,?_⟩
  intro x z l r
  have step := h x z (false::l) (false::r)
  apply (((record .left false _).thenDo (record .right false _)).thenDo step).slow
  have e := Nat.mul_le_mul_left k (Nat.add_le_add_right (f x) 1)
  change _ ≤ k*(s.eval (wt x)+1)+4
  omega

end SafeFind.Stacks
