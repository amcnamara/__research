import SafeFindMeasured

namespace SafeFind.Print
open Strip

private theorem select {X : Type} [Wire X] {x : X → Bool}
    (f : Bool → X → Word) (h : Prog x) (p : ∀ a, Prog (f a)) :
    Prog (fun i => f (x i) i) := by
  refine Prog.pointwise (Prog.test h (p true) (p false)) ?_
  intro i
  cases x i <;> rfl

def beginRowBits (x0 : Bool) := toWord (beginRow x0)

theorem beginRowBits.program {X : Type} [Wire X]
    {x0 : X → Bool} (hx0 : Prog x0) :
    Prog (fun i => beginRowBits (x0 i)) := by
  refine select (fun c _ => beginRowBits c) hx0 ?_
  intro b0
  exact Prog.lit

def distributeBits (x0 x1 x2 : Bool) := toWord (distribute x0 x1 x2)

theorem distributeBits.program {X : Type} [Wire X]
    {x0 x1 x2 : X → Bool} (hx0 : Prog x0) (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun i => distributeBits (x0 i) (x1 i) (x2 i)) := by
  refine select (fun c i => distributeBits c (x1 i) (x2 i)) hx0 ?_
  intro b0
  refine select (fun c i => distributeBits b0 c (x2 i)) hx1 ?_
  intro b1
  refine select (fun c _ => distributeBits b0 b1 c) hx2 ?_
  intro b2
  exact Prog.lit

def openTestBits (x0 : Bool) := toWord (openTest x0)

theorem openTestBits.program {X : Type} [Wire X]
    {x0 : X → Bool} (hx0 : Prog x0) :
    Prog (fun i => openTestBits (x0 i)) := by
  refine select (fun c _ => openTestBits c) hx0 ?_
  intro b0
  exact Prog.lit

def visitBits (x0 x1 x2 x3 x4 : Bool) := toWord (visit x0 x1 x2 x3 x4)

theorem visitBits.program {X : Type} [Wire X]
    {x0 x1 x2 x3 x4 : X → Bool} (hx0 : Prog x0) (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun i => visitBits (x0 i) (x1 i) (x2 i) (x3 i) (x4 i)) := by
  refine select (fun c i => visitBits c (x1 i) (x2 i) (x3 i) (x4 i)) hx0 ?_
  intro b0
  refine select (fun c i => visitBits b0 c (x2 i) (x3 i) (x4 i)) hx1 ?_
  intro b1
  refine select (fun c i => visitBits b0 b1 c (x3 i) (x4 i)) hx2 ?_
  intro b2
  refine select (fun c i => visitBits b0 b1 b2 c (x4 i)) hx3 ?_
  intro b3
  refine select (fun c _ => visitBits b0 b1 b2 b3 c) hx4 ?_
  intro b4
  exact Prog.lit

def shutBits (x0 : Bool) := toWord (shut x0)

theorem shutBits.program {X : Type} [Wire X]
    {x0 : X → Bool} (hx0 : Prog x0) :
    Prog (fun i => shutBits (x0 i)) := by
  refine select (fun c _ => shutBits c) hx0 ?_
  intro b0
  exact Prog.lit

def returnBitBits (x0 : Bool) := toWord (returnBit x0)

theorem returnBitBits.program {X : Type} [Wire X]
    {x0 : X → Bool} (hx0 : Prog x0) :
    Prog (fun i => returnBitBits (x0 i)) := by
  refine select (fun c _ => returnBitBits c) hx0 ?_
  intro b0
  exact Prog.lit

def blankBits (n : ℕ) := (List.range n).flatMap fun _ => toWord blank
def distributeBitsFor (v : Word) (r : Row) (j : ℕ) :=
  distributeBits r.1 (enabled r j) (bit v j)
def testBitsFor (v : Word) (r : Row) (j : ℕ) :=
  visitBits r.1 (enabled r j) (bit v j) (prefixFlag v r j) (prefixFlag v r (j+1))

theorem blankBits.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => blankBits (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => blankBits p) ?_ hx1
  unfold blankBits
  find_prog

theorem distributeBitsFor.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Row} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => distributeBitsFor (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : Word × Row × ℕ => distributeBitsFor p.1 p.2.1 p.2.2) := by
    unfold distributeBitsFor
    find_prog
  exact via3 distributeBitsFor localCode hx1 hx2 hx3

theorem testBitsFor.program {X : Type} [Wire X]
    {x1 : X → Word} {x2 : X → Row} {x3 : X → ℕ}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => testBitsFor (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : Word × Row × ℕ => testBitsFor p.1 p.2.1 p.2.2) := by
    unfold testBitsFor
    find_prog
  exact via3 testBitsFor localCode hx1 hx2 hx3


def rowBits (k : ℕ) (v : Word) (r : Row) (f : Bool) :=
  beginRowBits f ++ (List.range v.length).flatMap (distributeBitsFor v r) ++
    blankBits (k-(18*v.length+5)) ++
  (blankBits 4 ++ openTestBits r.1 ++ (List.range v.length).flatMap (testBitsFor v r) ++
    shutBits r.1 ++ toWord lock ++ blankBits (k-(18*v.length+10))) ++
  (blankBits 5 ++ (List.range v.length).flatMap (fun j => returnBitBits (bit v j)) ++
    blankBits (k-(18*v.length+5)))

theorem row_eq (k : ℕ) (v : Word) (r : Row) (f : Bool) :
    rowBits k v r f = toWord (bands k v r f) := by
  simp only [rowBits,toWord,bands,bandA,bandB,bandC,List.flatMap_append,List.flatMap_assoc,
    blankN,dist,gate,ret]
  rfl

theorem rowBits.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → Word} {x3 : X → Row} {x4 : X → Bool}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => rowBits (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × Word × Row × Bool => rowBits p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold rowBits
    find_prog
  exact via4 rowBits localCode hx1 hx2 hx3 hx4

end SafeFind.Print
