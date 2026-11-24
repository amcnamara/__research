import PhysicalPnp.OracleCertificateEnumerationParallel

/-! Fixed finite control for descending binary certificate enumeration.
The left and right stacks are a zipper for the ordinary checker tape;
the other four tracks retain the unary input and the binary counter. -/
namespace PhysicalPnp.OracleCertificateEnumeration

open Parallel
open Stack (Bank)

inductive Reg | raw | unary | count | temp | left | right
  deriving Fintype, DecidableEq

def row (a b c d e f : X) : Reg → X
  | .raw => a | .unary => b | .count => c | .temp => d | .left => e | .right => f

@[simp] theorem row_raw (a b c d e f : X) : row a b c d e f .raw = a := rfl
@[simp] theorem row_unary (a b c d e f : X) : row a b c d e f .unary = b := rfl
@[simp] theorem row_count (a b c d e f : X) : row a b c d e f .count = c := rfl
@[simp] theorem row_temp (a b c d e f : X) : row a b c d e f .temp = d := rfl
@[simp] theorem row_left (a b c d e f : X) : row a b c d e f .left = e := rfl
@[simp] theorem row_right (a b c d e f : X) : row a b c d e f .right = f := rfl

def edits (a b c d e f : Parallel.Edit X := keep) := row a b c d e f

inductive Mode (q a : ℕ) where
  | first | load | carry | addBack | prep | duplicate | zeros | zeroBack
  | simulate (state : Fin (q+1)) | west (next : Control q) (saved : Symbol a)
  | clean | minus | subBack
  deriving DecidableEq, Fintype

def bit (b : Bool) : Symbol a := .inl (.bit b)
def blank : Symbol a := .inl .blank
def delim : Symbol a := .inl .delimiter

def after (p : Control q) : Mode q a ⊕ Bool :=
  match p with | .live i => .inl (.simulate i) | .halt true => .inr true | .halt false => .inl .clean

def graph (D : Machine) : Graph Reg (Symbol D.workSymbols) (Mode D.extraStates D.workSymbols)
  | .first,o => match o .raw with
    | some (.inl (.bit false)) => (.inl .load,edits (a:=pop) (b:=push (bit false)))
    | _ => (.inr false,edits)
  | .load,o => match o .raw with
    | none => (.inl .prep,edits)
    | some (.inl (.bit false)) => (.inl .carry,edits (a:=pop) (b:=push (bit false)))
    | _ => (.inr false,edits)
  | .carry,o => match o .count with
    | some (.inl (.bit true)) => (.inl .carry,edits (c:=pop) (d:=push (bit false)))
    | none => (.inl .addBack,edits (c:=push (bit true)))
    | _ => (.inl .addBack,edits (c:=put (bit true)))
  | .addBack,o => match o .temp with
    | some a => (.inl .addBack,edits (c:=push a) (d:=pop))
    | none => (.inl .load,edits)
  | .prep,o => match o .count with
    | some a => (.inl .prep,edits (c:=pop) (d:=push a))
    | none => (.inl .duplicate,edits)
  | .duplicate,o => match o .temp with
    | some a => (.inl .duplicate,edits (c:=push a) (d:=pop) (f:=push a))
    | none => (.inl .zeros,edits (f:=push delim))
  | .zeros,o => match o .unary with
    | some a => (.inl .zeros,edits (b:=pop) (d:=push a) (f:=push a))
    | none => (.inl .zeroBack,edits)
  | .zeroBack,o => match o .temp with
    | some a => (.inl .zeroBack,edits (b:=push a) (d:=pop))
    | none => (.inl (.simulate 0),edits)
  | .simulate i,o =>
    let op := D.transition i ((o .right).getD blank)
    match op.move with
    | .stay => (after op.control,edits (f:=put op.write))
    | .right => (after op.control,edits (e:=push op.write) (f:=pop))
    | .left => (.inl (.west op.control ((o .left).getD blank)),edits (e:=pop) (f:=put op.write))
  | .west p a,_ => (after p,edits (f:=push a))
  | .clean,o => if (o .left).isNone && (o .right).isNone then (.inl .minus,edits)
    else (.inl .clean,edits (e:=pop) (f:=pop))
  | .minus,o => match o .count with
    | none => (.inr false,edits)
    | some (.inl (.bit false)) => (.inl .minus,edits (c:=pop) (d:=push (bit true)))
    | _ => (.inl .subBack,edits (c:=put (bit false)))
  | .subBack,o => match o .temp with
    | some a => (.inl .subBack,edits (c:=push a) (d:=pop))
    | none => (.inl .prep,edits)

def bank (raw : Word) (n : ℕ) (count temp : Word) (l r : List (Symbol a)) : Bank Reg (Symbol a) :=
  row (raw.map bit) (List.replicate n (bit false)) (count.map bit) (temp.map bit) l r

@[simp] theorem top_row (a b c d e f : List X) :
    tops (row a b c d e f) = row a.head? b.head? c.head? d.head? e.head? f.head? := by
  funext r; cases r <;> rfl

@[simp] theorem edit_row (a b c d e f : List X) (m n o p q r : Parallel.Edit X) :
    (fun i => ((row m n o p q r) i).apply ((row a b c d e f) i)) =
    row (m.apply a) (n.apply b) (o.apply c) (p.apply d) (q.apply e) (r.apply f) := by
  funext z; cases z <;> rfl

@[simp] theorem keeps (a : List X) : (keep : Parallel.Edit X).apply a=a := rfl
@[simp] theorem drops (a : List X) : (pop : Parallel.Edit X).apply a=a.tail := rfl
@[simp] theorem pushes (v : X) (a : List X) : (push v).apply a=v::a := rfl
@[simp] theorem puts (v : X) (a : List X) : (put v).apply a=v::a.tail := rfl

def Runs (D : Machine) (q : Mode D.extraStates D.workSymbols ⊕ Bool) (a : Bank Reg (Symbol D.workSymbols))
    (budget : ℕ) (k : Mode D.extraStates D.workSymbols ⊕ Bool) (b : Bank Reg (Symbol D.workSymbols)) :=
  ∃t≤budget,Path (graph D) q a t k b

theorem Runs.zero (D : Machine) (q a) : Runs D q a 0 q a := ⟨0,by omega,.nil _ _⟩

theorem Runs.one (D : Machine) (q a k b) (step : next (graph D) q a=(k,b)) :
    Runs D (.inl q) a 1 k b := by
  refine ⟨1,le_rfl,.step ?_⟩
  rw [step]
  exact .nil _ _

theorem Runs.join {D : Machine} {q k j a b c t u} (first : Runs D q a t k b) (rest : Runs D k b u j c) :
    Runs D q a (t+u) j c := by
  obtain ⟨s,hs,one⟩ := first
  obtain ⟨r,hr,two⟩ := rest
  exact ⟨s+r,Nat.add_le_add hs hr,one.join two⟩

theorem Runs.mono {D : Machine} {q a t k b u} (h : Runs D q a t k b) (budget : t≤u) : Runs D q a u k b :=
  let ⟨s,hs,run⟩ := h
  ⟨s,hs.trans budget,run⟩

end PhysicalPnp.OracleCertificateEnumeration
