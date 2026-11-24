import PhysicalPnp.MachineReduction
import Mathlib.Tactic

/-! Finite zipper proofs on the actual two-sided single-head tape. The
forward and backward lists share one absolute head square. Each crossed
square costs one transition, including when its symbol is unchanged. -/
namespace PhysicalPnp.OracleOrdinaryVerifier.Tape

open ConeLoader

def cell (blank : A) (left right : List A) : ℤ→A
  | .ofNat k=>right[k]?.getD blank
  | .negSucc k=>left[k]?.getD blank

def memory (blank : A) (p : ℤ) (left right : List A) (j : ℤ) := cell blank left right (j-p)

def front (blank : A) (p : ℤ) (left right : List A) (q : Q) : Frame Q A :=
  ⟨p,.inl q,memory blank p left right⟩

def back (blank : A) (p : ℤ) (left right : List A) (q : Q) : Frame Q A :=
  front blank p left.tail (left.headD blank::right) q

@[simp] theorem read_head (v : A) (p : ℤ) (l r : List A) :
    memory v p l r p=r.headD v := by cases r <;> simp [memory,cell]

private theorem paint_right (v a : A) (p : ℤ) (l r : List A) :
    Function.update (memory v p l r) p a=memory v (p+1) (a::l) r.tail := by
  funext j
  obtain ⟨k,rfl⟩ : ∃ k : ℤ,j=p+k := ⟨j-p,by omega⟩
  cases k with
  | ofNat k=>
    cases k with
    | zero=>
      rw [show p+Int.ofNat 0=p by simp,Function.update_self]
      unfold memory
      rw [show p-(p+1)=Int.negSucc 0 by omega]
      rfl
    | succ k=>
      have diff : p+Int.ofNat (k+1)≠p := by simp only [Int.ofNat_eq_natCast]; omega
      have shift : p+Int.ofNat (k+1)-(p+1)=Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
      simp only [Function.update_of_ne diff,memory,add_sub_cancel_left,shift,cell]
      cases r <;> rfl
  | negSucc k=>
    have diff : p+Int.negSucc k≠p := by omega
    have shift : p+Int.negSucc k-(p+1)=Int.negSucc (k+1) := by omega
    simp [Function.update_of_ne diff,memory,shift,cell]

private theorem paint_left (v a : A) (p : ℤ) (l r : List A) :
    Function.update (memory v p l r) p a=memory v (p-1) l.tail (l.headD v::a::r.tail) := by
  funext j
  obtain ⟨k,rfl⟩ : ∃ k : ℤ,j=p+k := ⟨j-p,by omega⟩
  cases k with
  | ofNat k=>
    cases k with
    | zero=>
      rw [show p+Int.ofNat 0=p by simp,Function.update_self]
      unfold memory
      rw [show p-(p-1)=1 by omega]
      rfl
    | succ k=>
      have diff : p+Int.ofNat (k+1)≠p := by simp only [Int.ofNat_eq_natCast]; omega
      have shift : p+Int.ofNat (k+1)-(p-1)=Int.ofNat (k+2) := by simp only [Int.ofNat_eq_natCast]; omega
      simp only [Function.update_of_ne diff,memory,add_sub_cancel_left,shift,cell]
      cases r <;> rfl
  | negSucc k=>
    have diff : p+Int.negSucc k≠p := by omega
    cases k with
    | zero=>
      have shift : p+Int.negSucc 0-(p-1)=0 := by omega
      simp only [Function.update_of_ne diff,memory,add_sub_cancel_left,shift,cell]
      cases l <;> rfl
    | succ k=>
      have shift : p+Int.negSucc (k+1)-(p-1)=Int.negSucc k := by omega
      simp only [Function.update_of_ne diff,memory,add_sub_cancel_left,shift,cell]
      cases l <;> rfl

section Motion
variable (P : Table Q A) (v : A) (p : ℤ) (l r : List A) (q next : Q) (write : A)

theorem right (h : P.act q (r.headD v)=⟨.right,.inl next,write⟩) :
    P.step (front v p l r q)=front v (p+1) (write::l) r.tail next := by
  simp only [front,Table.step,read_head,h,Direction.offset,paint_right]

theorem left (h : P.act q (r.headD v)=⟨.left,.inl next,write⟩) :
    P.step (front v p l r q)=back v (p-1) l (write::r.tail) next := by
  simp only [front,back,Table.step,read_head,h,Direction.offset,paint_left,←sub_eq_add_neg]

theorem back_left (h : P.act q (l.headD v)=⟨.left,.inl next,write⟩) :
    P.step (back v p l r q)=back v (p-1) l.tail (write::r) next := by
  apply left
  exact h

theorem back_right (h : P.act q (l.headD v)=⟨.right,.inl next,write⟩) :
    P.step (back v p l r q)=front v (p+1) (write::l.tail) r next := by
  apply right
  exact h

theorem halt (h : P.act q (r.headD v)=⟨.stay,.inr b,write⟩) :
    (P.step (front v p l r q)).ctrl=.inr b := by simp only [Table.step,front,read_head,h]

end Motion

theorem walk_right (P : Table Q A) (v : A) (q : Q) (xs : List A)
    (act : ∀a∈xs,P.act q a=⟨.right,.inl q,a⟩) (p : ℤ) (l r : List A) :
    P.run (front v p l (xs++r) q) xs.length=front v (p+xs.length) (xs.reverse++l) r q := by
  induction xs generalizing p l with
  | nil=>simp [Table.run]
  | cons a xs ih=>
    have step:=right P v p l ((a::xs)++r) q q a (act a (.head _))
    rw [List.length_cons,show xs.length+1=1+xs.length by omega,Table.run_add]
    simp only [Table.run] at step ⊢
    rw [step]
    simp only [List.cons_append,List.tail_cons]
    rw [ih (fun u h=>act u (.tail _ h))]
    simp [add_assoc,add_left_comm,add_comm]

theorem walk_left (P : Table Q A) (v : A) (q : Q) (xs : List A)
    (act : ∀a∈xs,P.act q a=⟨.left,.inl q,a⟩) (p : ℤ) (l r : List A) :
    P.run (back v p (xs++l) r q) xs.length=back v (p-xs.length) l (xs.reverse++r) q := by
  induction xs generalizing p r with
  | nil=>simp [Table.run]
  | cons a xs ih=>
    have step:=back_left P v p ((a::xs)++l) r q q a (act a (.head _))
    rw [List.length_cons,show xs.length+1=1+xs.length by omega,Table.run_add]
    simp only [Table.run] at step ⊢
    rw [step]
    simp only [List.cons_append,List.tail_cons]
    rw [ih (fun u h=>act u (.tail _ h))]
    simp [sub_sub,add_assoc,add_left_comm,add_comm]

end PhysicalPnp.OracleOrdinaryVerifier.Tape
