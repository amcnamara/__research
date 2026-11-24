import PhysicalPnp.HistoryWriterStreamCompiler
import PhysicalPnp.UnaryClock

/-! A fixed native two-cursor machine enumerates every ordered pair of
original input positions. Its finite truth table receives both raw marks
and both strict comparisons, so it can emit equality, an input-selected
bit, or any other Boolean table on those four observations. -/
namespace PhysicalPnp.HistoryWriter.Stream.Grid

abbrev Rule := Mark→Mark→Bool→Bool→Bool

def entry (f : Rule) (x : Word) (i j : ℕ) :=
  f (layout x [] i) (layout x [] j) (decide (i<j)) (decide (j<i))

def row (f : Rule) (x : Word) (i : ℕ) : ℕ→ℕ→Word
  | _,0=>[]
  | j,k+1=>entry f x i j :: row f x i (j+1) k

def rows (f : Rule) (x : Word) : ℕ→ℕ→Word
  | _,0=>[]
  | i,k+1=>row f x i 0 x.length ++ rows f x (i+1) k

def square (f : Rule) (x : Word) := rows f x 0 x.length

inductive State | outer | inner | getRow | getCol (value : Mark) (lt : Bool)
  | put (bit : Bool) | incCol | incRow
  deriving Fintype, DecidableEq

def graph (f : Rule) : Graph Bool State
  | .outer => .point false (fun v=>if v.raw=.delimiter then .reset none else .stay (some .inner))
  | .inner => .point true (fun v=>if v.raw=.delimiter then .reset (some .incRow) else .stay (some .getRow))
  | .getRow => .point false (fun v=>.stay (some (.getCol v.raw (v.right (some true)))))
  | .getCol m lt => .point true (fun v=>.stay (some (.put (f m v.raw lt (v.right (some false))))))
  | .put b => .emit b (some .incCol)
  | .incCol => .point true (fun _=>.bump (some .inner))
  | .incRow => .point false (fun _=>.bump (some .outer))

private def bank (i j : ℕ) (out : Word) : Bank Bool := ⟨fun b=>if b then j else i,out⟩

@[simp] private theorem fst_cursor (i j : ℕ) (ys : Word) : (bank i j ys).reg false=i := rfl
@[simp] private theorem snd_cursor (i j : ℕ) (ys : Word) : (bank i j ys).reg true=j := rfl

@[simp] private theorem set_row (i j v : ℕ) (out : Word) : set (bank i j out) false v=bank v j out := by
  unfold set bank; congr 1; funext b; cases b <;> simp [Function.update_apply]

@[simp] private theorem set_col (i j v : ℕ) (out : Word) : set (bank i j out) true v=bank i v out := by
  unfold set bank; congr 1; funext b; cases b <;> simp [Function.update_apply]

private theorem single {G : Graph R Q} [DecidableEq R] (x : Word) (q : Q) (b : Bank R)
    (p : Option Q) (c : Bank R) (step : next x b (G q)=(p,c)) :
    Path G x (some q) b 1 p c := by
  apply Path.step
  rw [step]
  exact .nil _ _

open private layout_delimiter from PhysicalPnp.UnaryClock

private theorem delim (x : Word) (i : ℕ) : layout x [] i=.delimiter ↔ i=x.length := by
  simpa only [Int.natCast_inj] using layout_delimiter x [] (i:ℤ)

private theorem cell_run (f : Rule) (x : Word) (i j : ℕ) (inside : j<x.length) (ys : Word) :
    Path (graph f) x (some .inner) (bank i j ys) 5 (some .inner)
      (bank i (j+1) (ys++[entry f x i j])) := by
  apply Path.step
  have act : next x (bank i j ys) (graph f .inner)=(some State.getRow,bank i j ys) := by
    simp [graph,next,view,delim,Nat.ne_of_lt inside]
  rw [act]
  apply Path.step
  apply Path.step
  apply Path.step
  apply Path.step
  change Path _ _ (some State.inner) (set (bank i j (ys++[entry f x i j])) true (j+1)) 0 _ _
  rw [set_col]; exact .nil _ _

private theorem row_run (f : Rule) (x : Word) (i j k : ℕ) (end_ : j+k=x.length) (ys : Word) :
    Path (graph f) x (some .inner) (bank i j ys) (5*k+2) (some .outer)
      (bank (i+1) 0 (ys++row f x i j k)) := by
  induction k generalizing j ys with
  | zero =>
    simp only [Nat.add_zero] at end_
    subst j
    simp only [Nat.mul_zero,Nat.zero_add,row,List.append_nil]
    apply Path.step
    have act : next x (bank i x.length ys) (graph f .inner)=(some .incRow,bank i 0 ys) := by
      simp [graph,next,view,delim]
    rw [act]
    apply Path.step
    change Path _ _ (some State.outer) (set (bank i 0 ys) false (i+1)) 0 _ _
    rw [set_row]; exact .nil _ _
  | succ k ih =>
    have next := cell_run f x i j (by omega) ys
    have rest := ih (j+1) (by omega) (ys++[entry f x i j])
    simpa [row,Nat.mul_add,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using next.append rest

private theorem rows_run (f : Rule) (x : Word) (i k : ℕ) (end_ : i+k=x.length) (ys : Word) :
    Path (graph f) x (some .outer) (bank i 0 ys) (k*(5*x.length+3)+1) none
      (bank 0 0 (ys++rows f x i k)) := by
  induction k generalizing i ys with
  | zero =>
    simp only [Nat.add_zero] at end_
    subst i
    simp only [Nat.zero_mul,Nat.zero_add,rows,List.append_nil]
    apply single
    simp [graph,next,view,delim]
  | succ k ih =>
    have front : Path (graph f) x (some .outer) (bank i 0 ys) 1 (some .inner) (bank i 0 ys) := by
      apply single
      have ne : i≠x.length := by omega
      simp [graph,next,view,bank,delim,ne]
    have middle := row_run f x i 0 x.length (by omega) ys
    have rest := ih (i+1) (by omega) (ys++row f x i 0 x.length)
    have time : 1+(5*x.length+2)+(k*(5*x.length+3)+1)=(k+1)*(5*x.length+3)+1 := by ring
    simpa only [time,rows,List.append_assoc] using (front.append middle).append rest

noncomputable def ticks : Polynomial ℕ := Polynomial.X*(5*Polynomial.X+3)+1

theorem writes (f : Rule) : MachineReduction.Writes (square f) := by
  apply Stream.writes (graph f) (some .outer) _ ticks
  intro x
  have run := rows_run f x 0 x.length (by omega) []
  have zero_eq : bank 0 0 []=zero Bool := by
    unfold bank zero; congr 1; funext b; cases b <;> rfl
  exact ⟨x.length*(5*x.length+3)+1,by simp [ticks],_,by simpa [zero_eq,square] using run,rfl⟩

theorem row_length (f : Rule) (x : Word) (i j k : ℕ) : (row f x i j k).length=k := by
  induction k generalizing j with
  | zero=>rfl
  | succ k ih=>simp [row,ih]

theorem size (f : Rule) (x : Word) : (square f x).length=x.length^2 := by
  have all (i k : ℕ) : (rows f x i k).length=k*x.length := by
    induction k generalizing i with
    | zero=>simp [rows]
    | succ k ih=>simp [rows,row_length,ih,Nat.add_mul,Nat.add_comm]
  simpa [square,pow_two] using all 0 x.length

private theorem at_row (f : Rule) (x : Word) (i j k v : ℕ) (lt : v<k) :
    (row f x i j k)[v]?=some (entry f x i (j+v)) := by
  induction k generalizing j v with
  | zero=>omega
  | succ k ih=>
    cases v with
    | zero=>simp [row]
    | succ v=>
      rw [row,List.getElem?_cons_succ,ih (j+1) v (by omega)]
      congr 2
      omega

/-- The bit at the physical output address i*n+j is the selected local table entry. -/
theorem indexed (f : Rule) (x : Word) (i j : Fin x.length) :
    (square f x)[i.val*x.length+j.val]?=some (entry f x i.val j.val) := by
  have all (a k u : ℕ) (lt : u<k) :
      (rows f x a k)[u*x.length+j.val]?=some (entry f x (a+u) j.val) := by
    induction k generalizing a u with
    | zero=>omega
    | succ k ih=>
      cases u with
      | zero=>
        have small : j.val<(row f x a 0 x.length).length := by rw [row_length]; exact j.isLt
        simpa [rows,List.getElem?_append_left small] using at_row f x a 0 x.length j.val j.isLt
      | succ u=>
        rw [rows,show (u+1)*x.length+j.val=x.length+(u*x.length+j.val) by ring]
        have first : (row f x a 0 x.length).length≤x.length+(u*x.length+j.val) := by rw [row_length]; omega
        rw [List.getElem?_append_right first,row_length,Nat.add_sub_cancel_left,ih (a+1) u (by omega)]
        congr 2; omega
  simpa [square] using all 0 x.length i.val i.isLt

end PhysicalPnp.HistoryWriter.Stream.Grid
