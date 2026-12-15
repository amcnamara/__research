import ExtractCells

/-! Every input, stack and coin of the reduced caller is a finite list.
The evaluator does not use the analytic bound or a semantic reader.
Sums use repeated additions, and capped powers use truncated scans. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
set_option linter.unusedSectionVars false


namespace Loop.Binary
open Source Schedule Machine

abbrev Grid := List (List (List Bool))

def grid {n : ℕ} (M : CNF n) : Grid :=
  List.ofFn fun i => List.ofFn fun j => collect 2 fun b => M i j b

structure Frame where
  table : Grid
  tape : List Bit
  locals : List ℕ

namespace Frame

def push (v : Frame) (i : ℕ) := {v with locals := i :: v.locals}
def pop (v : Frame) := {v with locals := v.locals.tail}
def cell (v : Frame) (d i j k : ℕ) := (((v.push d).push i).push j).push k

def bit (v : Frame) (i j : ℕ) (b : Bit) : Bool :=
  (((v.table.getD i []).getD j []).getD b.val false)

def semantic (v : Frame) : Env :=
  ⟨v.table.length,fun i j b => v.bit i.val j.val b,
    fun i => v.tape.getD i 0,fun i => v.locals.getD i 0⟩

theorem growing (v : Frame) (i : ℕ) : (v.push i).semantic = v.semantic.push i := by
  unfold push semantic Env.push
  congr 1
  funext j
  cases j <;> simp [List.getD_cons_zero,List.getD_cons_succ]

theorem shrinking (v : Frame) : v.pop.semantic = v.semantic.pop := by
  unfold pop semantic Env.pop
  congr 1
  funext j
  cases v.locals <;> simp [List.getD_cons_succ]

theorem cell_eq (v : Frame) (d i j k : ℕ) :
    (v.cell d i j k).semantic = v.semantic.cell d i j k := by
  simp only [cell,growing,Env.cell]

def atCell (v : Frame) (i j b : ℕ) : ℕ :=
  if i < v.table.length ∧ j < v.table.length then (v.bit i j b).toNat else 0

theorem atCell_eq (v : Frame) (i j b : ℕ) :
    v.atCell i j b = v.semantic.query i j b := by
  unfold Env.query atCell semantic
  dsimp only
  by_cases hi : i < v.table.length
  · by_cases hj : j < v.table.length
    · simp [hi,hj]
    · simp [hj]
  · simp [hi]

end Frame

/-- Iterate in descending index order. Every partial sum lies between
zero and the total, including at the end of a long list. -/
def gather (x : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0,z => z
  | n+1,z => gather x n (z+x n)

theorem gather_eq (x : ℕ → ℕ) (n z : ℕ) :
    gather x n z = z + ∑ i ∈ range n, x i := by
  induction n generalizing z with
  | zero => simp [gather]
  | succ n ih => rw [gather,ih,sum_range_succ]; omega

def subtotal (x : ℕ → ℕ) (n : ℕ) := gather x n 0

theorem subtotal_eq (x : ℕ → ℕ) (n : ℕ) : subtotal x n = ∑ i : Fin n, x i.val := by
  rw [Fin.sum_univ_eq_sum_range,subtotal,gather_eq,zero_add]

/-- Keep only a bounded running value. Return immediately on saturation,
even when the requested exponent exceeds the interpreter stack limit. -/
def rolling (b : ℕ) : ℕ → ℕ → ℕ
  | 0,z => z
  | k+1,z => if z = b then b else rolling b k (min (z+z) b)

theorem rolling_eq (b k z : ℕ) : rolling b k (min z b) = min (2^k*z) b := by
  induction k generalizing z with
  | zero => simp [rolling]
  | succ k ih =>
    by_cases hz : b ≤ z
    · have hb : b ≤ 2^(k+1)*z :=
        hz.trans (Nat.le_mul_of_pos_left _ (by positivity))
      rw [rolling,min_eq_right hz,if_pos rfl,min_eq_right hb]
    · have he := lt_of_not_ge hz
      rw [rolling,min_eq_left he.le,if_neg he.ne,ih,pow_succ]
      ring_nf

def arithmetic (o : Op) (x y : ℕ) : ℕ :=
  match o with
  | .smaller => if x < y then 1 else 0
  | .limited => rolling y x (min 1 y)
  | _ => 0

def execute : Expr → Frame → ℕ
  | .const k,_ => k
  | .size,v => v.table.length
  | .top,v => v.locals.getD 0 0
  | .old a,v => execute a v.pop
  | .op o a b,v => arithmetic o (execute a v) (execute b v)
  | .cond p a b,v => if execute p v = 1 then execute a v else execute b v
  | .input i j b,v => v.atCell (execute i v) (execute j v) (execute b v)
  | .coin i,v => (v.tape.getD (execute i v) 0).val
  | .total n a,v => subtotal (fun i => execute a (v.push i)) (execute n v)
  | .invoke C w t p s f,v =>
    send C (execute w v) (execute t v)
      (fun d i j k => execute p (v.cell d i j k))
      (fun i => execute s (v.push i)) (execute f v)

theorem execute_eq (a : Expr) (h : Unary.basic a) (v : Frame) :
    execute a v = a.eval v.semantic := by
  induction a generalizing v with
  | const | size | top => rfl
  | old _ ih => rw [execute,ih h,Frame.shrinking,Expr.eval]
  | op o a b ha hb =>
    rw [execute,ha h.2.1,hb h.2.2,Expr.eval]
    rcases h.1 with rfl|rfl
    · simp [arithmetic,Op.doOp,flag]
    · simp [arithmetic,Op.doOp,rolling_eq]
  | cond p a b hp ha hb =>
    rw [execute,hp h.1,ha h.2.1,hb h.2.2,Expr.eval]
  | input i j b hi hj hb =>
    rw [execute,hi h.1,hj h.2.1,hb h.2.2,Frame.atCell_eq,Expr.eval]
  | coin i hi => rw [execute,hi h,Expr.eval]; rfl
  | total n a hn ha =>
    simp only [execute,hn h.1,subtotal_eq,ha h.2,Frame.growing,Expr.eval]
  | invoke C w t p s f hw ht hp hs hf =>
    simp only [execute,hw h.1,ht h.2.1,hp h.2.2.1,hs h.2.2.2.1,hf h.2.2.2.2,
      Frame.growing,Frame.cell_eq,send_eq,Expr.eval]

#print axioms gather_eq
#print axioms rolling_eq
#print axioms execute_eq

variable {n t : ℕ}

theorem grid_length (M : CNF n) : (grid M).length = n := by simp [grid]

theorem grid_read (M : CNF n) (w : List Bit) (i j : Fin n) (b : Bit) :
    Frame.bit ⟨grid M,w,[]⟩ i.val j.val b = M i j b := by
  simp only [Frame.bit,grid,List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,j.isLt,
    dite_true,Option.getD_some]
  rcases cases_bit b with rfl|rfl <;> rfl

theorem grid_eq (M : CNF n) (l : Grid) (r : Stream) (w : List Bit)
    (ht : l.length = n)
    (hm : ∀ i j : Fin n, ∀ b : Bit, Frame.bit ⟨l,w,[]⟩ i.val j.val b = M i j b)
    (hr : ∀ i, w.getD i 0 = r i) :
    Frame.semantic ⟨l,w,[]⟩ = Env.init M r := by
  subst n
  have hm' : (fun i j : Fin l.length => Frame.bit ⟨l,w,[]⟩ i.val j.val) = M := by
    funext i j b; exact hm i j b
  simp only [Frame.semantic,Env.init,hm',hr]
  rfl

theorem initial (M : CNF n) (w : Bits t) :
    Frame.semantic ⟨grid M,List.ofFn w,[]⟩ = Env.init M (Layout.extend w) := by
  apply grid_eq M _ _ _ (grid_length M) (grid_read M _)
  intro i
  simp only [Layout.extend,List.getD_eq_getElem?_getD,List.getElem?_ofFn]
  split <;> rfl

#print axioms initial

end Loop.Binary
end PublicExtraction
