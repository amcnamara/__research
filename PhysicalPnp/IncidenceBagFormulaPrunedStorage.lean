import PhysicalPnp.IncidenceBagFormulaPruned

/-! An actual self-delimiting binary spelling for one retained table. Widths
are public at the chart node. A row marker distinguishes an empty list from
one rank-zero row. Successive encodings can be parsed without external lengths. -/
namespace PhysicalPnp.IncidenceBag.Formula.Setup

open Work (Term Packed)

def rowStream {v c : ℕ} : List (Packed v c) → Word
  | []=>[false]
  | (a,b)::rs=>true::(a.toList++b.toList++rowStream rs)

theorem rowStream_length (rs : List (Packed v c)) :
    (rowStream rs).length=1+rs.length*(v+c+1) := by
  induction rs with
  | nil=>simp [rowStream]
  | cons r rs ih=>
    obtain ⟨a,b⟩:=r
    simp only [rowStream,List.length_cons,List.length_append,Vector.length_toList,ih,Nat.succ_mul]
    omega

private def getVector (n : ℕ) (src : Word) : Option (Vector Bool n × Word) :=
  let chunk:=src.take n
  if size:chunk.length=n then some (⟨chunk.toArray,by simpa using size⟩,src.drop n) else none

private theorem getVector_emit (a : Vector Bool n) (tail : Word) :
    getVector n (a.toList++tail)=some (a,tail) := by
  have first : (a.toList++tail).take n=a.toList := List.take_left' (by simp)
  have room : ((a.toList++tail).take n).length=n := by rw [first]; simp
  have last : (a.toList++tail).drop n=tail := List.drop_left' (by simp)
  simp only [getVector,dif_pos room,Option.some.injEq,Prod.mk.injEq,last,and_true]
  apply Vector.toArray_inj.mp
  change ((a.toList++tail).take n).toArray=a.toArray
  simp [first]

def readRowFuel (v c : ℕ) : ℕ→Word→Option (List (Packed v c) × Word)
  | 0,_ | _+1,[]=>none
  | _+1,false::tail=>some ([],tail)
  | fuel+1,true::rest=>do
    let (a,x) ← getVector v rest
    let (b,y) ← getVector c x
    let (more,tail) ← readRowFuel v c fuel y
    return ((a,b)::more,tail)

private theorem read_fuel (rs : List (Packed v c)) (tail : Word) (fuel : ℕ)
    (room : rs.length+1≤fuel) :
    readRowFuel v c fuel (rowStream rs++tail)=some (rs,tail) := by
  induction rs generalizing fuel with
  | nil=>cases fuel <;> simp_all [readRowFuel,rowStream]
  | cons r rs ih=>
    rcases r with ⟨a,b⟩
    cases fuel with
    | zero=>simp at room
    | succ fuel=>
      have fit : rs.length+1≤fuel := by simpa using room
      simp [rowStream,List.append_assoc,readRowFuel,getVector_emit,ih fuel fit]

def readRowStream (v c : ℕ) (src : Word) := readRowFuel v c src.length src

theorem readRowStream_emit (rs : List (Packed v c)) (tail : Word) :
    readRowStream v c (rowStream rs++tail)=some (rs,tail) := by
  apply read_fuel
  rw [List.length_append,rowStream_length]
  have one:=Nat.le_mul_of_pos_right rs.length (by omega : 0<v+c+1)
  omega

theorem rowStream_injective (v c : ℕ) : Function.Injective (@rowStream v c) := by
  intro a b eq
  have h:=readRowStream_emit a []
  rw [eq,readRowStream_emit] at h
  injection h with h
  exact (congrArg Prod.fst h).symm

def retainedStream (t : Term v c) := rowStream (Work.Pruned.report t).value

theorem retained_length (t : Term v c) :
    (retainedStream t).length=1+(Work.tree t).pruned.card*(v+c+1) := by
  rw [retainedStream,rowStream_length,Work.Pruned.row_count]

theorem retained_bound (t : Term v c) (w k : ℕ)
    (widthCap : Work.width t≤w) (kept : Examples.peak (Work.tree t)≤k) :
    (retainedStream t).length≤1+k*(w+1) := by
  have localCount (tree : Tree v c) : tree.pruned.card≤Examples.peak tree := by cases tree <;> simp [Examples.peak]
  rw [retained_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul ((localCount _).trans kept)
    (Nat.add_le_add_right ((Work.root_width t).trans widthCap) 1)) 1

end PhysicalPnp.IncidenceBag.Formula.Setup
