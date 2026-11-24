import PhysicalPnp.FixedSearchDotFirstReaderRows

/-! A row program selects one of four independent cursors on the same input.
A unit row reports its sign and whether the numerical name is zero. A row
with at least three literals reports the third sign. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

open Std.Sat (CNF)

inductive Reg where
  | left | right | count | backup
  deriving DecidableEq, Fintype, Repr

inductive Info where
  | empty | unary (sign zero : Bool) | binary | triple (third : Bool)
  deriving DecidableEq, Fintype, Repr

def add (i : Info) (s zero : Bool) : Info :=
  match i with
  | .empty => .unary s zero
  | .unary _ _ => .binary
  | .binary => .triple s
  | .triple b => .triple b

def summary (c : CNF.Clause (Fin d)) : Info :=
  c.foldl (fun i l => add i l.2 (decide (l.1.val=0))) .empty

@[simp] theorem summary_unit (j : Fin d) (s : Bool) :
    summary [(j,s)]=.unary s (decide (j.val=0)) := rfl

@[simp] theorem summary_pair (a b : Fin d × Bool) : summary [a,b]=.binary := rfl

@[simp] theorem summary_triple (a b c : Fin d × Bool) : summary [a,b,c]=.triple c.2 := rfl

structure Driver (Q : Type) where
  side : Q → Reg
  dispatch : Q → Info → Bool ⊕ Q
  eof : Q → Bool

inductive Rows (P : Driver Q) {d : ℕ} :
    Q → CNF (Fin d) → CNF (Fin d) → CNF (Fin d) → CNF (Fin d) → Bool → Prop where
  | leftEnd (h : P.side p = .left) : Rows P p [] R C B (P.eof p)
  | leftStop (h : P.side p = .left) (cmd : P.dispatch p (summary c) = .inl b) :
      Rows P p (c::L) R C B b
  | leftNext (h : P.side p = .left) (cmd : P.dispatch p (summary c) = .inr p')
      (rest : Rows P p' L R C B b) : Rows P p (c::L) R C B b
  | rightEnd (h : P.side p = .right) : Rows P p L [] C B (P.eof p)
  | rightStop (h : P.side p = .right) (cmd : P.dispatch p (summary c) = .inl b) :
      Rows P p L (c::R) C B b
  | rightNext (h : P.side p = .right) (cmd : P.dispatch p (summary c) = .inr p')
      (rest : Rows P p' L R C B b) : Rows P p L (c::R) C B b
  | countEnd (h : P.side p = .count) : Rows P p L R [] B (P.eof p)
  | countStop (h : P.side p = .count) (cmd : P.dispatch p (summary c) = .inl b) :
      Rows P p L R (c::C) B b
  | countNext (h : P.side p = .count) (cmd : P.dispatch p (summary c) = .inr p')
      (rest : Rows P p' L R C B b) : Rows P p L R (c::C) B b
  | backupEnd (h : P.side p = .backup) : Rows P p L R C [] (P.eof p)
  | backupStop (h : P.side p = .backup) (cmd : P.dispatch p (summary c) = .inl b) :
      Rows P p L R C (c::B) b
  | backupNext (h : P.side p = .backup) (cmd : P.dispatch p (summary c) = .inr p')
      (rest : Rows P p' L R C B b) : Rows P p L R C (c::B) b

end PhysicalPnp.FixedSearch.DotGreedyReader
