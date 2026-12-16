import SafeFindCounters

namespace SafeFind.Stacks.Has
open Bound
variable {A B : Type} [Wire A] [Wire B]

theorem cons : Has (fun p : A × List A => p.1::p.2) := by
  refine ⟨.put .data true,1,?_⟩
  rintro ⟨x,l⟩ z a b
  rw [put_cons]
  exact record .data true _

theorem tail : Has (List.tail : List A → List A) := by
  obtain ⟨d,p,h⟩ := discard A
  refine ⟨.read .data d (.put .data false),p+2,?_⟩
  intro x z l r
  cases x with
  | nil => exact (zero .data _ (record .data false (z,l,r))).slow (by
      change 2 ≤ p.eval 0+2; omega)
  | cons x v =>
    rw [put_cons,List.cons_append,List.append_assoc]
    apply (one .data _ (h x _ _ _)).slow
    have le := p.mono (show wt x ≤ wt (x::v) by rw [wt_cons]; omega)
    exact Nat.add_le_add le (show 1≤2 by decide)

theorem head : Has (fun p : List A × A => p.1.headD p.2) := by
  obtain ⟨d,p,h⟩ := left (A:=A) (B:=List A × A)
  refine ⟨.read .data d .skip,p+2,?_⟩
  rintro ⟨x,b⟩ z l r
  cases x with
  | nil => exact (zero .data _ (idle (serialize b++z,l,r))).slow (by
      change 2 ≤ p.eval _+2; omega)
  | cons x v =>
    have large := p.mono (show wt (x,v,b) ≤ wt (x::v,b) by
      simp only [wt_pair,wt_cons]; omega)
    have read := h (x,v,b) z l r
    rw [put_pair,put_pair,←List.append_assoc] at read
    rw [put_pair,put_cons,List.cons_append,List.cons_append]
    exact (one .data _ read).slow (Nat.add_le_add large (show 1≤2 by decide))

def inc (p : A × ℕ) := p.2+1

omit [Wire A] in
theorem inc_fold (l : List A) (n : ℕ) :
    reduce inc n l = n+l.length := by
  unfold reduce
  induction l generalizing n with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons,inc,ih,List.length_cons]; omega

theorem length : Has (List.length : List A → ℕ) := by
  have step : Has (@inc A) := right.seq succ
  refine (fold same (lit (b:=0)) step ⟨arg,?_⟩).ext ?_
  · intro a j
    rw [inc_fold,Nat.zero_add,wt_num,arg_eval]
    exact (length_le_wt _).trans (wt_take ..)
  · intro a
    rw [inc_fold,Nat.zero_add]

def back (p : A × List A) := p.1::p.2

omit [Wire A] in
theorem back_fold (l v : List A) : reduce back v l = l.reverse++v := by
  unfold reduce
  induction l generalizing v with
  | nil => rfl
  | cons x l ih => rw [List.foldl_cons,back,ih,List.reverse_cons,List.append_assoc]; rfl

theorem wt_reverse (l : List A) : wt l.reverse=wt l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons,wt_append,ih,wt_cons,wt_cons,wt_nil]
    omega

theorem revAppend : Has (fun p : List A × List A => p.1.reverse ++ p.2) := by
  refine (fold left right (f:=@back A) cons ⟨arg,?_⟩).ext (fun _ => back_fold ..)
  rintro ⟨u,v⟩ j
  rw [back_fold,wt_append,wt_reverse,arg_eval,wt_pair]
  exact Nat.add_le_add_right (wt_take ..) _

theorem reverse : Has (List.reverse : List A → List A) :=
  ((same.pair (lit (b:=[]))).seq revAppend).ext fun _ => List.append_nil _

theorem append : Has (fun p : List A × List A => p.1++p.2) :=
  (reverse.first.seq revAppend).ext fun x => by simp [List.reverse_reverse]

end SafeFind.Stacks.Has
