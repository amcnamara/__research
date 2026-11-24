import PhysicalPnp.Locality
import Mathlib.Data.List.OfFn

/-! A finite parallel line with a materialized next row at each tick. The
public length specifies the opcode sequence. Every cell runs the same
nearest-neighbor operation, with zero boundary values outside the line.
The only distinguished hardware location in the loader is its left end. -/
namespace PhysicalPnp.FixedSearch.Crossing.Parallel

structure Cell where
  stored : Bool
  moving : Bool
  marker : Bool
  deriving DecidableEq, Fintype, Repr

def zero : Cell := ⟨false,false,false⟩

inductive Op | alignMark | align | compare | gather deriving DecidableEq, Fintype, Repr

def gate : Op → Rule Cell
  | .alignMark, l,c,r => ⟨c.stored,r.moving,l.marker⟩
  | .align, _,c,r => ⟨c.stored,r.moving,c.marker⟩
  | .compare, _,c,_ => ⟨!c.marker && (c.stored ^^ c.moving),false,false⟩
  | .gather, _,c,r => ⟨c.stored,c.stored || r.moving,false⟩

def install : Bool → Word → List Cell
  | _,[] => []
  | first,b::bs => ⟨b,b,first⟩::install false bs

def load (x : Word) : Array Cell := (install true x).toArray

def peek (r : Array Cell) (i : ℕ) := r[i]?.getD zero

private def left (r : Array Cell) : ℕ → Cell | 0 => zero | i+1 => peek r i

def tick (op : Op) (r : Array Cell) : Array Cell :=
  Array.ofFn (fun i : Fin r.size => gate op (left r i.val) (peek r i.val) (peek r (i.val+1)))

/-- Count one parallel local-gate evaluation for every installed cell in
one layer. The sequential evaluator also reports their total. -/
def execute : List Op → Array Cell → Array Cell × ℕ
  | [],r => (r,0)
  | op::ops,r =>
    let rest := execute ops (tick op r)
    (rest.1,r.size+rest.2)

def schedule (L : ℕ) : List Op :=
  let m := L/2
  let mark := min 2 m
  List.replicate mark .alignMark ++ List.replicate (m-mark) .align ++ [.compare] ++ List.replicate m .gather

def run (x : Word) : Bool × ℕ :=
  let end_ := execute (schedule x.length) (load x)
  ((peek end_.1 0).moving,end_.2)

@[simp] theorem install_length (first : Bool) (x : Word) : (install first x).length=x.length := by
  induction x generalizing first with
  | nil => rfl
  | cons _ _ ih => simp [install,ih]

@[simp] theorem load_size (x : Word) : (load x).size=x.length := by simp [load]
@[simp] theorem tick_size (op : Op) (r : Array Cell) : (tick op r).size=r.size := by simp [tick]

theorem resources (ops : List Op) (r : Array Cell) : (execute ops r).1.size=r.size ∧
    (execute ops r).2=r.size*ops.length := by
  induction ops generalizing r with
  | nil => simp [execute]
  | cons op ops ih =>
    obtain ⟨size,cost⟩ := ih (tick op r)
    simp [execute,size,cost,Nat.mul_succ,Nat.add_comm]

theorem depth (L : ℕ) : (schedule L).length=2*(L/2)+1 := by
  simp [schedule]; omega

private theorem word_at (first : Bool) (x : Word) (i : ℕ) :
    ((install first x)[i]?.getD zero).stored=x[i]?.getD false ∧
    ((install first x)[i]?.getD zero).moving=x[i]?.getD false ∧
    ((install first x)[i]?.getD zero).marker=(first && decide (i=0) && decide (i<x.length)) := by
  induction x generalizing first i with
  | nil => simp [install,zero]
  | cons b bs ih => cases i with
    | zero => simp [install]
    | succ i => simpa only [install,List.getElem?_cons_succ,Nat.succ_ne_zero,decide_false,
        Bool.and_false,Bool.false_and] using ih false i

theorem load_at (x : Word) (i : ℕ) : (peek (load x) i).stored=x[i]?.getD false ∧
    (peek (load x) i).moving=x[i]?.getD false ∧
    (peek (load x) i).marker=(decide (i=0) && decide (i<x.length)) := by
  simpa [peek,load] using word_at true x i

/-- Each input cell draws its two data bits from its own ordinary tape
square, with no remote input access and no precomputed address labels. -/
theorem raw_load (x : Word) (i : Fin x.length) :
    let b := decide (layout x [] i.val=.bit true)
    peek (load x) i.val=⟨b,b,decide (i.val=0)⟩ := by
  have inside : i.val<(x.map Mark.bit).length := by simp
  have atBit : layout x [] i.val=.bit x[i.val] := by
    simp [layout,inside,List.getElem?_append_left,List.getElem?_eq_getElem i.isLt]
  have ⟨h,m,t⟩ := load_at x i.val
  rw [atBit]
  have val : x[i.val]?.getD false=x[i.val] := by simp [List.getElem?_eq_getElem i.isLt]
  cases cell : peek (load x) i.val with
  | mk a b tag => simp_all

private def layers (op : Op) : ℕ → Array Cell → Array Cell
  | 0,r => r
  | k+1,r => tick op (layers op k r)

@[simp] private theorem layers_size (op : Op) (k : ℕ) (r : Array Cell) : (layers op k r).size=r.size := by
  induction k with
  | zero => rfl
  | succ k ih => simp [layers,ih]

private theorem execute_append (xs ys : List Op) (r : Array Cell) :
    (execute (xs++ys) r).1=(execute ys (execute xs r).1).1 := by
  induction xs generalizing r with
  | nil => rfl
  | cons op xs ih => exact ih (tick op r)

private theorem execute_same (k : ℕ) (op : Op) (r : Array Cell) :
    (execute (List.replicate k op) r).1=layers op k r := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ',execute_append,ih]; rfl

private theorem tick_at (op : Op) (r : Array Cell) (i : ℕ) (hi : i<r.size) :
    peek (tick op r) i=gate op (left r i) (peek r i) (peek r (i+1)) := by
  simp [peek,tick,Array.getElem?_eq_getElem,hi]

private theorem outside (r : Array Cell) (i : ℕ) (hi : r.size≤i) : peek r i=zero := by
  simp [peek,Array.getElem?_eq_none hi]

private def alignLaw (op : Op) : Prop := op=.alignMark ∨ op=.align

private theorem align_at (op : Op) (aligns : alignLaw op) (r : Array Cell) (i : ℕ) :
    (peek (tick op r) i).stored=(peek r i).stored ∧ (peek (tick op r) i).moving=(peek r (i+1)).moving := by
  by_cases h : i<r.size
  · rw [tick_at _ _ _ h]; rcases aligns with rfl|rfl <;> exact ⟨rfl,rfl⟩
  · rw [outside _ _ (by simp; omega),outside _ _ (by omega),outside _ _ (by omega)]
    exact ⟨rfl,rfl⟩

private theorem aligned (op : Op) (aligns : alignLaw op) (k : ℕ) (r : Array Cell) (i : ℕ) :
    (peek (layers op k r) i).stored=(peek r i).stored ∧ (peek (layers op k r) i).moving=(peek r (i+k)).moving := by
  induction k generalizing i with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    obtain ⟨home,move⟩ := align_at op aligns (layers op k r) i
    exact ⟨home.trans (ih i).1,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using move.trans (ih (i+1)).2⟩

private def Marks (r : Array Cell) (index : ℕ) := ∀i,i<r.size → (peek r i).marker=decide (i=index)

private theorem mark_moves (r : Array Cell) (index : ℕ) (h : Marks r index) : Marks (tick .alignMark r) (index+1) := by
  intro i inRange
  have hi : i<r.size := by simpa using inRange
  rw [tick_at _ _ _ hi]
  cases i with
  | zero => rfl
  | succ j => simpa [gate,left] using h j (by omega)

private theorem mark_fixed (r : Array Cell) (index k : ℕ) (h : Marks r index) : Marks (layers .align k r) index := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro i inside
    rw [layers,tick_at _ _ i (by simpa [layers] using inside)]
    exact ih i (by simpa [layers] using inside)

private theorem gather_at (r : Array Cell) (i : ℕ) :
    (peek (tick .gather r) i).stored=(peek r i).stored ∧
    (peek (tick .gather r) i).moving=((peek r i).stored || (peek r (i+1)).moving) := by
  by_cases h : i<r.size
  · rw [tick_at _ _ _ h]; exact ⟨rfl,rfl⟩
  · rw [outside _ _ (by simp; omega),outside _ _ (by omega),outside _ _ (by omega)]
    exact ⟨rfl,rfl⟩

private theorem collect (k : ℕ) (r : Array Cell) (off : ∀i,(peek r i).moving=false) (i : ℕ) :
    (peek (layers .gather k r) i).stored=(peek r i).stored ∧
    ((peek (layers .gather k r) i).moving=true ↔ ∃j,j<k ∧ (peek r (i+j)).stored=true) := by
  induction k generalizing i with
  | zero => simp [layers,off]
  | succ k ih =>
    obtain ⟨home,more⟩ := gather_at (layers .gather k r) i
    refine ⟨home.trans (ih i).1,?_⟩
    rw [layers,more,(ih i).1,Bool.or_eq_true,(ih (i+1)).2]
    constructor
    · rintro (yes|⟨j,hj,yes⟩)
      · exact ⟨0,Nat.zero_lt_succ _,by simpa using yes⟩
      · exact ⟨j+1,by omega,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using yes⟩
    · rintro ⟨j,hj,yes⟩
      cases j with
      | zero => exact Or.inl (by simpa using yes)
      | succ j => exact Or.inr ⟨j,by omega,by simpa [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using yes⟩

/-- On an odd file of length 2m+1, the final site-zero bit is exactly the
existence of a disagreement between the two m-bit blocks outside sign site 2.
The final raw framing bit lies outside both compared blocks. -/
theorem compares (x : Word) (m : ℕ) (width : x.length=2*m+1) (two : 2≤m) :
    (run x).1=true ↔ ∃j,j<m ∧ j≠2 ∧ x[j]?.getD false≠x[m+j]?.getD false := by
  let initial := load x
  let marked := layers .alignMark 2 initial
  let ready := layers .align (m-2) marked
  let checked := tick .compare ready
  have half : x.length/2=m := by omega
  have out : (run x).1=(peek (layers .gather m checked) 0).moving := by
    simp only [run,schedule,half,min_eq_left two,execute_append,execute_same,execute,initial,marked,ready,checked]
  have where0 : Marks initial 0 := by
    intro i hi
    have small : i<x.length := by simpa [initial] using hi
    simpa [small,initial] using (load_at x i).2.2
  have marker := mark_fixed marked 2 (m-2) (mark_moves _ 1 (mark_moves _ 0 where0))
  have off (i : ℕ) : (peek checked i).moving=false := by
    by_cases valid : i<ready.size
    · rw [show checked=tick .compare ready from rfl,tick_at _ _ _ valid]; rfl
    · rw [outside _ _ (by simpa [checked] using Nat.le_of_not_gt valid)]; rfl
  rw [out,(collect m checked off 0).2]
  simp only [Nat.zero_add]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  have first := aligned .alignMark (Or.inl rfl) 2 initial j
  have second := aligned .align (Or.inr rfl) (m-2) marked j
  have moved := (aligned .alignMark (Or.inl rfl) 2 initial (j+(m-2))).2
  have atJ : j<ready.size := by simp [ready,marked,initial,width]; omega
  rw [show checked=tick .compare ready from rfl,tick_at _ _ _ atJ]
  change (! (peek ready j).marker && ((peek ready j).stored ^^ (peek ready j).moving))=true ↔ _
  rw [marker j atJ,second.1,first.1,second.2,moved,show j+(m-2)+2=m+j by omega,
    (load_at x j).1,(load_at x (m+j)).2.1]
  by_cases ne : j=2 <;> cases x[j]?.getD false <;> cases x[m+j]?.getD false <;> simp_all

end PhysicalPnp.FixedSearch.Crossing.Parallel
