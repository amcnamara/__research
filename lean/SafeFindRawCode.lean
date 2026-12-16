import SafeFindPlateCode

namespace SafeFind.Raw
open Print Strip TwoIndependentStripReadings
local instance : Neg F := ⟨fun x => 0-x⟩

private theorem switcher {X Y : Type} [Wire X] [Wire Y] {x : X → Bool}
    (f : Bool → X → Y) (h : Prog x) (p : ∀ a, Prog (f a)) :
    Prog (fun i => f (x i) i) := by
  refine Prog.pointwise (Prog.test h (p true) (p false)) ?_
  intro i
  cases x i <;> rfl

def guide (f : Bool) := (header f).map token
theorem guide.program {X : Type} [Wire X]
    {x1 : X → Bool}
    (hx1 : Prog x1) :
    Prog (fun a => guide (x1 a)) := by
  refine Prog.seq (g:=fun p : Bool => guide p) ?_ hx1
  refine switcher (fun i _ => guide i) Prog.same (fun _ => Prog.lit)


def openB (s : Bool) := (enter s).map token
theorem openB.program {X : Type} [Wire X]
    {x1 : X → Bool}
    (hx1 : Prog x1) :
    Prog (fun a => openB (x1 a)) := by
  refine Prog.seq (g:=fun p : Bool => openB p) ?_ hx1
  refine switcher (fun i _ => openB i) Prog.same (fun _ => Prog.lit)


def finishB (s : Bool) := (leave s).map token
theorem finishB.program {X : Type} [Wire X]
    {x1 : X → Bool}
    (hx1 : Prog x1) :
    Prog (fun a => finishB (x1 a)) := by
  refine Prog.seq (g:=fun p : Bool => finishB p) ?_ hx1
  refine switcher (fun i _ => finishB i) Prog.same (fun _ => Prog.lit)


def mainA (s e : Bool) := (trackA s e).map token
theorem mainA.program {X : Type} [Wire X]
    {x1 : X → Bool} {x2 : X → Bool}
    (hx1 : Prog x1) (hx2 : Prog x2) :
    Prog (fun a => mainA (x1 a) (x2 a)) := by
  have localCode : Prog (fun p : Bool × Bool => mainA p.1 p.2) := by
    refine switcher (fun i v => mainA i v.2) (Prog.left Prog.same) ?_
    intro a
    refine switcher (fun b _ => mainA a b) (Prog.right Prog.same) ?_
    exact fun _ => Prog.lit
  exact via2 mainA localCode hx1 hx2


def mainB (s : Bool) := (trackB s).map token
theorem mainB.program {X : Type} [Wire X]
    {x1 : X → Bool}
    (hx1 : Prog x1) :
    Prog (fun a => mainB (x1 a)) := by
  refine Prog.seq (g:=fun p : Bool => mainB p) ?_ hx1
  refine switcher (fun i _ => mainB i) Prog.same (fun _ => Prog.lit)


def passive (n : ℕ) := (List.range n).map fun _ => token (rule (empty 1 1 1))
def tileRow (k b : ℕ) (r : Row) (f : Bool) :=
  let after := passive (k-(18*b+5))
  let send := guide f ++ (List.range b).flatMap (fun i => mainA r.1 (enabled r i)) ++ after
  let test := openB r.1 ++ (List.range b).flatMap (fun _ => mainB r.1) ++
    (finishB r.1 ++ passive (k-(18*b+10)))
  let recv := passive 5 ++ (List.range b).flatMap (fun _ => trackC.map token) ++ after
  send ++ test ++ recv

def build (k b : ℕ) (rs : Matrix) :=
  if rs.isEmpty then [] else
  tileRow k b (rs.headD (false,[])) true ++ rs.tail.flatMap (fun r => tileRow k b r false)

theorem quiet_price (n : ℕ) : (quiet n).map token=passive n := by
  simp [quiet,passive,List.map_const']

theorem tileRow_eq (k b : ℕ) (r : Row) (f : Bool) :
    (one k b r f).map token=tileRow k b r f := by
  simp only [one,planA,planB,planC,List.map_append,List.map_flatMap,quiet_price]
  rfl

theorem build_rows (k b : ℕ) (rs : Matrix) :
    build k b rs=(rows k b true rs).map token := by
  have again (qs : Matrix) :
      (rows k b false qs).map token=qs.flatMap (fun r => tileRow k b r false) := by
    induction qs with
    | nil => rfl
    | cons r qs ih =>
      rw [rows,List.map_append,ih,tileRow_eq,List.flatMap_cons]
  cases rs with
  | nil => rfl
  | cons r rs =>
    rw [rows,List.map_append,tileRow_eq,again]
    rfl

theorem passive.program {X : Type} [Wire X]
    {x1 : X → ℕ}
    (hx1 : Prog x1) :
    Prog (fun a => passive (x1 a)) := by
  refine Prog.seq (g:=fun p : ℕ => passive p) ?_ hx1
  unfold passive
  find_prog

theorem tileRow.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Row} {x4 : X → Bool}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) (hx4 : Prog x4) :
    Prog (fun a => tileRow (x1 a) (x2 a) (x3 a) (x4 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Row × Bool => tileRow p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold tileRow
    find_prog
  exact via4 tileRow localCode hx1 hx2 hx3 hx4

theorem build.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Matrix}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => build (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Matrix => build p.1 p.2.1 p.2.2) := by
    unfold build
    find_prog
  exact via3 build localCode hx1 hx2 hx3


def materialize (a l : ℕ) (p : Source) :=
  packet (period a l p) (build (period a l p) (2*names a) (chart a l p))

theorem coincide (a l : ℕ) (p : Source) : materialize a l p=base a l p := by
  rw [materialize,build_rows]
  exact packet_ok a l p

theorem materialize.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => materialize (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source => materialize p.1 p.2.1 p.2.2) := by
    unfold materialize
    find_prog
  exact via3 materialize localCode hx1 hx2 hx3

theorem base.program {X : Type} [Wire X]
    {x1 : X → ℕ} {x2 : X → ℕ} {x3 : X → Source}
    (hx1 : Prog x1) (hx2 : Prog x2) (hx3 : Prog x3) :
    Prog (fun a => base (x1 a) (x2 a) (x3 a)) := by
  have localCode : Prog (fun p : ℕ × ℕ × Source => base p.1 p.2.1 p.2.2) := by
    refine Prog.pointwise (f:=fun p : ℕ × ℕ × Source => materialize p.1 p.2.1 p.2.2)
      ?_ (fun _ => coincide ..)
    find_prog
  exact via3 base localCode hx1 hx2 hx3


#print axioms base.program
end SafeFind.Raw
