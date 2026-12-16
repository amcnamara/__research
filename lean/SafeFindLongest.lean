import SafeFindFiled

/-! Off-promise cost test. Scan the width and all previous bans.
Copy the first full pair, append 11, consume the rest of the physical
tape, then restore the pair in order. No invocation sees a true word. -/
namespace SafeFind.Longest
open Machine

def skipRow (state ones zeros : ℕ) : Machine.Table :=
  [((state,[],[true]),(ones,[],[])),((state,[],[false]),(zeros,[],[]))]

def copyRow (state ones zeros : ℕ) (v : Word) : Machine.Table :=
  [((state,v,[true]),(ones,true::v,[])),((state,v,[false]),(zeros,false::v,[]))]

def throwRow (v : Word) : Machine.Table :=
  [((10,v,[true]),(10,v,[])),((10,v,[false]),(10,v,[])),((10,v,[]),(11,v,[true,true]))]

def putRow (b : Bool) : Machine.Table :=
  [((11,[true],[b]),(11,[],[true,b])),((11,[false],[b]),(11,[],[false,b])),
   ((11,[],[b]),(0,[],[b]))]

def fixed : Machine.Table :=
  skipRow 1 1 2 ++ skipRow 2 3 7 ++ skipRow 3 3 4 ++ skipRow 4 4 5 ++
  skipRow 5 6 6 ++ skipRow 6 2 2 ++ skipRow 7 8 8 ++
  [[],[true],[false]].flatMap (copyRow 8 8 9) ++
  [[],[true],[false]].flatMap (copyRow 9 9 10) ++
  [[],[true],[false]].flatMap throwRow ++ putRow true ++ putRow false

def exec : ℕ → Frame → Frame
  | 0,u => u
  | n+1,u => exec n (tick fixed u)

theorem join (n k : ℕ) (u : Frame) : exec (n+k) u=exec k (exec n u) := by
  induction n generalizing u with
  | zero => simp [exec]
  | succ n ih => rw [Nat.succ_add,exec,exec,ih]

theorem acts (t : Word) (n : ℕ) : Machine.run fixed t n=exec n (load t) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tick fixed (Machine.run fixed t n)=_
    rw [ih,join]
    rfl

theorem skip (n : ℕ) (u : Word) :
    exec (n+1) (1,[],serialize n++u) = (2,[],u) ∧
    exec (n+1) (3,[],serialize n++u) = (4,[],u) ∧
    exec (n+1) (4,[],serialize n++u) = (5,[],u) := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih =>
    rw [put_num,digits_succ]
    exact ih

theorem p5 (a : Bool) (z : Word) : tick fixed (5,[],a::z)=(6,[],z) := by cases a <;> rfl
theorem p6 (a : Bool) (z : Word) : tick fixed (6,[],a::z)=(2,[],z) := by cases a <;> rfl

theorem jump_two (a b : Bool) (z : Word) :
    exec 2 (5,[],a::b::z)=(2,[],z) := by
  rw [exec,p5,exec,p6,exec]

theorem nextBan (e : Edge) (v : Pattern) (z : Word) :
    exec ((serialize (e,v)).length+1) (2,[],true::(serialize (e,v)++z))=(2,[],z) := by
  obtain ⟨i,j⟩ := e
  obtain ⟨a,b⟩ := v
  have ln (x : ℕ) : (serialize x).length=x+1 := by simp [put_num,digits]
  rw [put_pair,put_pair,put_pair,List.length_append,List.length_append,
    ln,ln,exec,List.append_assoc,List.append_assoc]
  change exec _ (3,[],serialize i ++ (serialize j ++ (serialize (a,b) ++ z))) = _
  rw [join,join (i+1) (j+1),(skip ..).2.1,(skip ..).2.2]
  exact jump_two a b z

theorem skipHistory (h : History) (z : Word) :
    exec (serialize h).length (2,[],serialize h++z)=(7,[],z) := by
  induction h with
  | nil => rfl
  | cons b l ih =>
    rw [put_cons,List.length_cons,List.length_append,List.cons_append,List.append_assoc,
      Nat.add_right_comm,join,nextBan]
    exact ih

#print axioms skipHistory
end SafeFind.Longest
