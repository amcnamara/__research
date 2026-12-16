import SafeFindLongest

namespace SafeFind.Longest
open Machine

theorem pushFirst (l : Word) (x : Bool) (z : Word) :
    tick fixed (8,l,x::z)=(if x then 8 else 9,x::l,z) := by
  cases x <;> rcases l with _ | ⟨_|_,l⟩ <;> rfl

theorem pushSecond (l : Word) (x : Bool) (z : Word) :
    tick fixed (9,l,x::z)=(if x then 9 else 10,x::l,z) := by
  cases x <;> rcases l with _ | ⟨_|_,l⟩ <;> rfl

theorem dropRest (l : Word) (x : Bool) (z : Word) :
    tick fixed (10,l,x::z)=(10,l,z) := by
  cases x <;> rcases l with _ | ⟨_|_,l⟩ <;> rfl

theorem addInk (l : Word) :
    tick fixed (10,l,[])=(11,l,[true,true]) := by
  rcases l with _ | ⟨_|_,l⟩ <;> rfl

theorem setBit (x : Bool) (l : Word) (b : Bool) (z : Word) :
    tick fixed (11,x::l,b::z)=(11,l,x::b::z) := by
  cases x <;> cases b <;> rfl

theorem endBit (b : Bool) (z : Word) :
    tick fixed (11,[],b::z)=(0,[],b::z) := by cases b <;> rfl

theorem capture (n : ℕ) (l z : Word) :
    exec (serialize n).length (8,l,serialize n++z)=(9,(serialize n).reverse++l,z) ∧
    exec (serialize n).length (9,l,serialize n++z)=(10,(serialize n).reverse++l,z) := by
  induction n generalizing l with
  | zero =>
    change exec 1 (8,l,false::z)=(9,false::l,z) ∧ exec 1 (9,l,false::z)=(10,false::l,z)
    simp only [exec,pushFirst,pushSecond,↓reduceIte,Bool.false_eq_true,and_self]
  | succ n ih =>
    have more : serialize (n+1)=true::serialize n := by rw [put_num,digits_succ]; rfl
    rw [more,List.length_cons,List.cons_append,List.reverse_cons,List.append_assoc,
      List.singleton_append,exec,pushFirst,exec,pushSecond]
    exact ih _

theorem discard (l z : Word) :
    exec (z.length+1) (10,l,z)=(11,l,[true,true]) := by
  induction z with
  | nil => exact addInk l
  | cons b z ih =>
    rw [List.length_cons,exec,dropRest]
    exact ih

theorem restore (l : Word) (b : Bool) (z : Word) :
    exec (l.length+1) (11,l,b::z)=(0,[],l.reverse++(b::z)) := by
  induction l generalizing b z with
  | nil => exact endBit b z
  | cons a l ih =>
    rw [List.length_cons,exec,setBit,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

#print axioms capture
#print axioms restore
end SafeFind.Longest
