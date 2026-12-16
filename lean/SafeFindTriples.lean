import SafeFindHandoff

/-! Explicit signed clauses in strip order. All literals use zero-based
names. In particular there is no implicit exactly-one gate at an edge. -/
namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

def window (w : Word) (o m : ℕ) := (w.drop o).take m
def fan (w : Word) (o : ℕ) : Code := (bit w o,bit w (o+3),bit w (o+6))

theorem in_window (w : Word) (o : ℕ) {i m : ℕ} (lt : i<m) :
    bit (window w o m) i = bit w (o+i) := by
  simp only [window,bit,List.getD_eq_getElem?_getD,List.getElem?_take,
    if_pos lt,List.getElem?_drop]

theorem size_window {w : Word} {o m : ℕ} (ok : o+m≤w.length) :
    (window w o m).length=m := by
  rw [window,List.length_take,List.length_drop]; omega

theorem subwindow (w : Word) (o : ℕ) {m i t : ℕ} (le : i+t≤m) :
    window (window w o m) i t = window w (o+i) t := by
  simp only [window,List.drop_take,List.take_take,List.drop_drop,Nat.min_eq_left
    (show t ≤ m-i by omega)]

theorem divide (w : Word) (o a b : ℕ) :
    window w o (a+b) = window w o a ++ window w (o+a) b := by
  simp only [window,←List.drop_drop]
  exact List.take_add ..

theorem window_fan (w : Word) (o : ℕ) : rare (window w o 9)=fan w o := by
  simp only [rare,fan,in_window _ _ (by decide : 0<9),in_window _ _ (by decide : 3<9),
    in_window _ _ (by decide : 6<9),Nat.add_zero]

def private3 (o : ℕ) : Formula :=
  [[Strip.down o,Strip.down (o+1),Strip.up (o+2)],[Strip.down o,Strip.up (o+1),Strip.down (o+2)],
   [Strip.down o,Strip.down (o+1),Strip.down (o+2)]]

def link3 (o t : ℕ) : Clause := [Strip.up (o+1),Strip.up (o+2),Strip.up (t+1)]
def bundle (o : ℕ) : Formula :=
  private3 o ++ private3 (o+3) ++ private3 (o+6) ++
    [link3 o (o+3),link3 (o+3) (o+6),link3 (o+6) o,[Strip.up (o+2),Strip.up (o+5),Strip.up (o+8)]]

theorem bundle_iff (w : Word) (o : ℕ) :
    Holds w (bundle o) ↔ passes (window w o 9)=true := by
  simp only [bundle,private3,link3,List.forall_mem_append,Holds,List.forall_mem_cons,
    List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true,hit_cons,hit_nil,or_false,
    up_read,down_read,Bool.not_eq_true,
    passes,ok13,modes,part,link,Bool.and_eq_true,Bool.or_eq_true,
    Nat.add_assoc]
  rw [in_window _ _ (by decide : 0<9)]
  rw [in_window _ _ (by decide : 1<9)]
  rw [in_window _ _ (by decide : 2<9)]
  rw [in_window _ _ (by decide : 3<9)]
  rw [in_window _ _ (by decide : 4<9)]
  rw [in_window _ _ (by decide : 5<9)]
  rw [in_window _ _ (by decide : 6<9)]
  rw [in_window _ _ (by decide : 7<9)]
  rw [in_window _ _ (by decide : 8<9)]
  simp only [Nat.add_zero, Bool.not_eq_true, and_assoc, or_assoc]

abbrev Strands := ℕ × ℕ × ℕ
def triple (j : ℕ) : Strands := (j,j+3,j+6)
def codes (w : Word) (t : Strands) : Code := (bit w t.1,bit w t.2.1,bit w t.2.2)
def cap (a b c : Strands) : Formula :=
  [[Strip.up a.1,Strip.up b.1,Strip.up c.1],[Strip.up a.2.1,Strip.up b.2.1,Strip.up c.2.1],[Strip.up a.2.2,Strip.up b.2.2,Strip.up c.2.2]]

theorem cap_iff (w : Word) (a b c : Strands) :
    Holds w (cap a b c) ↔ atLeast (codes w a) (codes w b) (codes w c)=true := by
  simp only [cap,Holds,List.forall_mem_cons,List.not_mem_nil,IsEmpty.forall_iff,
    implies_true,and_true,hit_cons,hit_nil,or_false,up_read,
    atLeast,codes,Bool.and_eq_true,Bool.or_eq_true,and_assoc,or_assoc]

end SafeFind.Raw
