import SafeFindAccumulate

namespace SafeFind.Stacks.Has
open Bound

theorem neg : Has Bool.not := by
  refine ⟨.read .data (.put .data false) (.put .data true),2,?_⟩
  intro x z l r
  cases x
  · exact zero .data _ (record .data true (z,l,r))
  · exact one .data _ (record .data false (z,l,r))

theorem both : Has (fun p : Bool × Bool => p.1 && p.2) := by
  refine (test left right (lit (b:=false))).ext ?_
  rintro ⟨x,y⟩
  cases x <;> rfl

theorem either : Has (fun p : Bool × Bool => p.1 || p.2) := by
  refine (test left (lit (b:=true)) right).ext ?_
  rintro ⟨x,y⟩
  cases x <;> rfl

theorem equal : Has (fun p : Bool × Bool => p.1 == p.2) := by
  refine (test left right (right.seq neg)).ext ?_
  rintro ⟨x,y⟩
  cases x <;> cases y <;> rfl

theorem pred : Has (fun i : ℕ => i-1) := by
  refine ⟨.read .data .skip (.put .data false),2,?_⟩
  intro i z l r
  cases i with
  | zero => exact zero .data _ (record .data false (z,l,r))
  | succ i =>
    rw [put_num,digits_succ]
    exact one .data _ (idle (serialize i++z,l,r))

theorem isZero : Has (fun i : ℕ => i == 0) := by
  obtain ⟨c,p,h⟩ := discard ℕ
  refine ⟨.read .data (.seq c (.put .data false)) (.put .data true),p+3,?_⟩
  intro i z l r
  cases i with
  | zero => exact (zero .data _ (record .data true (z,l,r))).slow (by
      change 2 ≤ p.eval 0+3; omega)
  | succ i =>
    rw [put_num,digits_succ]
    exact (one .data _ ((h i z l r).thenDo (record .data false _))).slow
      (Nat.add_le_add_right (p.mono (Nat.le_succ i)) 3)

theorem repeated_add (n m : ℕ) : (fun i : ℕ => i+1)^[n] m=n+m := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ',Function.comp_apply,ih,Nat.succ_add,Nat.succ_eq_add_one]

theorem repeated_sub (n m : ℕ) : (fun i : ℕ => i-1)^[n] m=m-n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ',Function.comp_apply,ih,Nat.sub_sub]

theorem plus : Has (fun p : ℕ × ℕ => p.1+p.2) := by
  refine (iterate left right succ ⟨arg,?_⟩).ext (fun _ => repeated_add ..)
  rintro ⟨n,m⟩ j hj
  rw [repeated_add,wt_num,wt_pair,wt_num,wt_num,arg_eval]
  exact Nat.add_le_add_right hj _

theorem minus : Has (fun p : ℕ × ℕ => p.1-p.2) := by
  refine (iterate right left pred ⟨arg,?_⟩).ext (fun _ => repeated_sub ..)
  rintro ⟨n,m⟩ j _
  rw [repeated_sub,wt_num,wt_pair,wt_num,wt_num,arg_eval]
  omega

theorem le : Has (fun p : ℕ × ℕ => decide (p.1≤p.2)) := by
  refine (minus.seq isZero).ext ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [Nat.sub_eq_zero_iff_le]

theorem lt : Has (fun p : ℕ × ℕ => decide (p.1<p.2)) := by
  refine (((right.pair left).seq le).seq neg).ext ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp

theorem eq : Has (fun p : ℕ × ℕ => p.1 == p.2) := by
  refine ((le.pair ((right.pair left).seq le)).seq both).ext ?_
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  omega

def multStep (u : (ℕ × ℕ) × ℕ × ℕ) := u.2.2+u.1.2

theorem partial_product (u : ℕ × ℕ) (j : ℕ) :
    advance (fun _ => 0) multStep u j=j*u.2 := by
  induction j with
  | zero => simp [advance]
  | succ j ih => rw [advance,multStep,ih,Nat.succ_mul]

theorem times : Has (fun p : ℕ × ℕ => p.1*p.2) := by
  have oneBit : Has multStep := ((right.seq right).pair (left.seq right)).seq plus
  refine (loop left lit oneBit (s:=fun _ => 0) ⟨arg*arg,?_⟩).ext (fun _ => partial_product ..)
  rintro ⟨n,m⟩ j hj
  change j≤n at hj
  rw [partial_product,wt_num,wt_pair,wt_num,wt_num,mul_eval,arg_eval]
  exact Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)

#print axioms times
end SafeFind.Stacks.Has
