import SafeFindCons

namespace SafeFind.Stacks.Has
open Bound
variable {A B C : Type} [Wire A] [Wire B] [Wire C]

omit [Wire A] in
theorem tails (j : ℕ) (l : List A) : List.tail^[j] l=l.drop j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ',Function.comp_apply,ih,List.tail_drop]

theorem drop : Has (fun p : ℕ × List A => p.2.drop p.1) := by
  refine (iterate left right tail ⟨arg,?_⟩).ext (fun _ => tails ..)
  rintro ⟨n,l⟩ j _
  rw [tails,arg_eval,wt_pair]
  dsimp only
  have h := wt_append (l.take j) (l.drop j)
  rw [List.take_append_drop] at h
  omega

theorem get : Has (fun p : List A × ℕ × A => p.1.getD p.2.1 p.2.2) := by
  refine (((((right.seq left).pair left).seq drop).pair (right.seq right)).seq head).ext ?_
  intro x
  rw [List.headD_eq_head?_getD,List.head?_drop,List.getD_eq_getElem?_getD]

theorem take : Has (fun p : ℕ × List A => p.2.take p.1) := by
  refine ((((((right.seq length).pair left).seq minus).pair
    (right.seq reverse)).seq drop).seq reverse).ext ?_
  rintro ⟨n,l⟩
  dsimp only
  rw [List.drop_reverse,List.reverse_reverse]
  by_cases h : n≤l.length
  · rw [show l.length-(l.length-n)=n by omega]
  · rw [show l.length-(l.length-n)=l.length by omega,List.take_length,
      List.take_of_length_le (by omega)]

def grow (x : List A × List A) := x.2++x.1

omit [Wire A] in
theorem grow_fold (l : List (List A)) (x : List A) :
    reduce grow x l=x++l.flatten := by
  unfold reduce
  induction l generalizing x with
  | nil => exact (List.append_nil _).symm
  | cons a l ih => rw [List.foldl_cons,grow,ih,List.flatten_cons,List.append_assoc]

theorem flat : Has (List.flatten : List (List A) → List A) := by
  have step : Has (@grow A) := (right.pair left).seq append
  refine (fold same (lit (b:=[])) step ⟨arg,?_⟩).ext ?_
  · intro a i
    rw [grow_fold,List.nil_append,arg_eval]
    exact (wt_flat _).trans (wt_take ..)
  · intro a
    exact grow_fold ..

def addIndex (x : ℕ × ℕ × List ℕ) := x.2.2 ++ [x.2.1]

theorem indices (n j : ℕ) : advance (fun _ => []) addIndex n j=List.range j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [advance,addIndex,ih,List.range_succ]

theorem range : Has List.range := by
  have step : Has addIndex :=
    ((right.seq right).pair (((right.seq left).pair lit).seq cons)).seq append
  refine (loop same (lit (b:=[])) step ⟨arg*(arg+1),?_⟩).ext (fun _ => indices ..)
  intro n j hj
  rw [indices]
  apply le_trans (wt_le_of_all (r:=n) (by
    intro i hi
    exact (List.mem_range.mp hi).le.trans hj))
  rw [List.length_range]
  exact Nat.mul_le_mul_right _ hj

def nextItem (f : A × B → C) (x : B × A × List C) :=
  (x.2.1,f (x.2.1,x.1)::x.2.2)

omit [Wire A] [Wire B] [Wire C] in
theorem traverse (f : A × B → C) (a : A) (l : List B) (rest : List C) :
    reduce (nextItem f) (a,rest) l = (a,(l.map fun b => f (a,b)).reverse++rest) := by
  unfold reduce
  induction l generalizing rest with
  | nil => rfl
  | cons b l ih =>
    rw [List.foldl_cons,nextItem,ih,List.map_cons,List.reverse_cons,List.append_assoc]
    rfl

theorem batch {f : A × B → C} (h : Has f) :
    Has (fun p : A × List B => p.2.map fun b => f (p.1,b)) := by
  have oneStep : Has (nextItem f) :=
    (right.seq left).pair (((((right.seq left).pair left).seq h).pair (right.seq right)).seq cons)
  obtain ⟨p,small⟩ := h.bounded
  refine (((fold right (left.pair (lit (b:=[]))) oneStep
    ⟨arg+arg*(p+1),?_⟩).seq right).seq reverse).ext ?_
  · rintro ⟨a,l⟩ j
    rw [traverse,List.append_nil,wt_pair,wt_reverse,wt_pair]
    let m := wt a+wt l
    have bound (b : B) (hb : b∈l.take j) : wt (f (a,b)) ≤ p.eval m := by
      have smaller := (wt_le_of_mem hb).trans (wt_take ..)
      apply (small _).trans (p.mono ?_)
      rw [wt_pair]
      exact Nat.add_le_add_left (by omega) _
    have len : (l.take j).length ≤ m :=
      (length_le_wt _).trans ((wt_take ..).trans (Nat.le_add_left _ _))
    exact Nat.add_le_add (Nat.le_add_right _ _) ((wt_map_le _ _ _ bound).trans
      (Nat.mul_le_mul_right _ len))
  · rintro ⟨a,l⟩
    rw [traverse,List.append_nil]
    exact List.reverse_reverse _

#print axioms get
#print axioms batch
end SafeFind.Stacks.Has
