import PhysicalPnp.FixedSearchLastRaw

/-! The ordinary machine on the canonical typed CNF writer. A suffix of
signed units gives its last-occurrence answer independently of all the
intermediate padding and earlier pins. -/
namespace PhysicalPnp.FixedSearch.Last

open Std.Sat
open private frame emitLiteral from PhysicalPnp.HistoryCNF

private def spelling (c : CNF.Clause (Fin d)) : List BinarySATRaw.Literal :=
  c.map fun l=>(l.1.val.bits,l.2)

private def spelled (F : CNF (Fin d)) : BinarySATRaw.Formula := F.map spelling

private theorem write_clause (c : CNF.Clause (Fin d)) :
    BinarySATRaw.clauseCode (spelling c)=frame emitLiteral (CNF.Clause.relabel Fin.val c) := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change true::(BinarySATRaw.literalCode (l.1.val.bits,l.2) ++ BinarySATRaw.clauseCode (spelling c))=
      true::(emitLiteral (l.1.val,l.2) ++ frame emitLiteral (CNF.Clause.relabel Fin.val c))
    rw [ih]
    rfl

private theorem written (F : CNF (Fin d)) : BinarySATRaw.code (spelled F)=HistoryCNF.serialize F := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change true::(BinarySATRaw.clauseCode (spelling c) ++ BinarySATRaw.code (spelled F))=
      true::(frame emitLiteral (CNF.Clause.relabel Fin.val c) ++ HistoryCNF.serialize F)
    rw [write_clause,ih]

private theorem numeral (n : ℕ) : n.bits.foldr Nat.bit 0=n := by
  induction n using Nat.binaryRec' with
  | z => simp
  | f b n h ih => simp [Nat.bits_append_bit n b h,ih]

private theorem same_name (i j : Fin d) : i.val.bits=j.val.bits ↔ i=j := by
  constructor
  · intro h
    exact Fin.ext (by simpa only [numeral] using congrArg (fun s : Word=>s.foldr Nat.bit 0) h)
  · rintro rfl; rfl

def lastSign (i : Fin d) (F : CNF (Fin d)) (initial : Bool) :=
  F.foldl (fun old c=>c.foldl (fun b l=>if l.1=i then l.2 else b) old) initial

private theorem agrees (i : Fin d) (F : CNF (Fin d)) (initial : Bool) :
    rawLast i.val.bits (spelled F) initial=lastSign i F initial := by
  simp [rawLast,spelled,lastClause,spelling,lastSign,List.foldl_map,same_name]

/-- A native quadratic clock for every typed formula with a leading
negative unit. Later clauses may be empty and names may repeat. -/
theorem predicts (i : Fin d) (F : CNF (Fin d)) :
    let x := HistoryCNF.serialize ([(i,false)]::F)
    (machine.run (machine.initial x []) (clock.eval x.length)).control=.halt (!(lastSign i F false)) := by
  have result:=raw_predicts i.val.bits (spelled F)
  change (machine.run (machine.initial (BinarySATRaw.code (spelled ([(i,false)]::F))) [])
    (clock.eval (BinarySATRaw.code (spelled ([(i,false)]::F))).length)).control=_ at result
  rw [written,agrees] at result
  exact result

theorem lastSign_append (i : Fin d) (F G : CNF (Fin d)) (initial : Bool) :
    lastSign i (F++G) initial=lastSign i G (lastSign i F initial) := List.foldl_append

theorem lastSign_units (i : Fin d) (ids : List (Fin d)) (v : Fin d→Bool) (initial : Bool) :
    lastSign i (ids.map (fun j=>[(j,v j)])) initial =
      if i∈ids then v i else initial := by
  induction ids generalizing initial with
  | nil => simp [lastSign]
  | cons j js ih =>
    change lastSign i (js.map (fun j=>[(j,v j)])) (if j=i then v j else initial)=_
    rw [ih]
    by_cases same : j=i
    · subst j; simp
    · simp [same,Ne.symm same]

theorem predicts_tail (i : Fin d) (F : CNF (Fin d)) (ids : List (Fin d)) (v : Fin d→Bool)
    (present : i∈ids) :
    let x := HistoryCNF.serialize ([(i,false)]::(F++ids.map (fun j=>[(j,v j)])))
    (machine.run (machine.initial x []) (clock.eval x.length)).control=.halt (!v i) := by
  simpa only [lastSign_append,lastSign_units,if_pos present] using
    predicts i (F++ids.map (fun j=>[(j,v j)]))

end PhysicalPnp.FixedSearch.Last
