import PhysicalPnp.FixedSearchDotGreedyReaderMachine

/-! The four cursor lists in a row derivation are tails of the actual
serialized binary word. Each literal sign, framed name digit and row
terminator is consumed by the finite-control program. -/
namespace PhysicalPnp.FixedSearch.DotGreedyReader

open Std.Sat (CNF)
open BinarySATCursors (Streams)
open private emitLiteral frame from PhysicalPnp.HistoryCNF
open private restRows marked from PhysicalPnp.FixedSearchDotFirstReaderRows

abbrev rawRows (F : CNF (Fin d)) := DotFirstReader.rawRows F

private abbrev Exec (P : Driver Q) (boot : Q) (q : Mode Q) (s : Streams Reg) (b : Bool) :=
  ∃t,BinarySATCursors.Runs (program P boot) q s t b

private def Follow (P : Driver Q) (boot : Q) : (Bool ⊕ Mode Q) → Streams Reg → Bool → Prop
  | .inl b,_,out => b=out
  | .inr q,s,out => Exec P boot q s out

private theorem consume (P : Driver Q) (boot : Q) (q : Mode Q) (v : Bool) (s : Streams Reg)
    {xs : List Mark} {out : Bool}
    (more : Follow P boot (onBit P q v) (Function.update s (P.side q.1) xs) out) :
    Exec P boot q (Function.update s (P.side q.1) (.bit v::xs)) out := by
  let j := P.side q.1
  have atHead : BinarySATCursors.read (Function.update s j (.bit v::xs)) j=.bit v := by
    simp [BinarySATCursors.read]
  have move : BinarySATCursors.update (advance j) (Function.update s j (.bit v::xs))=Function.update s j xs := by
    funext i
    by_cases h : i=j <;> simp [BinarySATCursors.update,advance,Function.update_apply,h]
  cases cmd : onBit P q v with
  | inl b =>
    rw [cmd] at more
    exact ⟨1,.halt (by simpa [program,←show j=P.side q.1 from rfl,atHead,cmd] using (show b=out from more))⟩
  | inr p =>
    rw [cmd] at more
    obtain ⟨t,done⟩ := more
    refine ⟨t+1,BinarySATCursors.Runs.next (q':=p) (f:=advance j) ?_ ?_⟩
    · simp [program,←show j=P.side q.1 from rfl,atHead,cmd]
    · rwa [move]

private theorem nameBits (P : Driver Q) (boot p : Q) (i : Info) (sign : Bool) (digits : Word)
    (s : Streams Reg) (empty : Bool) {tail : List Mark} {out : Bool}
    (more : Exec P boot (p,.lits (add i sign (empty && decide (digits=[]))))
      (Function.update s (P.side p) tail) out) :
    Exec P boot (p,.tag i sign empty)
      (Function.update s (P.side p) (marked (frame (fun b=>[b]) digits) tail)) out := by
  induction digits generalizing empty with
  | nil =>
    apply consume P boot (p,.tag i sign empty) false s
    simpa only [decide_true,Bool.and_true] using more
  | cons b ds ih =>
    apply consume P boot (p,.tag i sign empty) true s
    apply consume P boot (p,.digit i sign) b s
    apply ih false
    simpa only [List.cons_ne_nil,decide_false,Bool.and_false,Bool.false_and] using more

private theorem bits_empty (n : ℕ) : n.bits=[] ↔ n=0 := by
  constructor
  · intro h
    have eq := Nat.size_eq_bits_len n
    rw [h] at eq
    by_contra positive
    have bigger := Nat.size_pos.mpr (Nat.pos_of_ne_zero positive)
    simp_all
  · rintro rfl; exact Nat.zero_bits

private theorem literals (P : Driver Q) (boot p : Q) (s : Streams Reg) (i : Info) (c : CNF.Clause ℕ)
    {tail : List Mark} {out : Bool}
    (more : Follow P boot ((P.dispatch p (c.foldl (fun z l=>add z l.2 (decide (l.1=0))) i)).map id start)
      (Function.update s (P.side p) tail) out) :
    Exec P boot (p,.lits i) (Function.update s (P.side p) (marked (frame emitLiteral c) tail)) out := by
  induction c generalizing i with
  | nil => exact consume P boot (p,.lits i) false s more
  | cons lit cs ih =>
    obtain ⟨k,b⟩ := lit
    have further := ih (add i b (decide (k=0))) more
    have name := nameBits P boot p i b k.bits s true (by simpa only [bits_empty,Bool.true_and] using further)
    have step := consume P boot (p,.lits i) true s (consume P boot (p,.sign i) b s name)
    simpa only [frame,emitLiteral,marked,List.cons_append,List.map_cons,List.map_append,List.append_assoc] using step

private theorem whole (P : Driver Q) (boot p : Q) (s : Streams Reg) {c : CNF.Clause (Fin d)} {F out}
    (front : s (P.side p)=rawRows (c::F))
    (more : Follow P boot ((P.dispatch p (summary c)).map id start)
      (Function.update s (P.side p) (rawRows F)) out) : Exec P boot (start p) s out := by
  have same : Function.update s (P.side p) (rawRows (c::F))=s := by rw [←front,Function.update_eq_self]
  rw [←same]
  rw [show rawRows (c::F)=_ from restRows c F]
  apply consume P boot (start p) true s
  apply literals
  simpa only [summary,CNF.Clause.relabel,List.foldl_map] using more

private theorem empty (P : Driver Q) (boot p : Q) (s : Streams Reg)
    (front : s (P.side p)=rawRows ([] : CNF (Fin d))) : Exec P boot (start p) s (P.eof p) := by
  have read : BinarySATCursors.read s (P.side p)=.bit false := by rw [BinarySATCursors.read,front]; rfl
  exact ⟨1,.halt (by simp [program,start,read,onBit])⟩

private theorem rows_aux {P : Driver Q} (boot : Q) {p L R C B out}
    (trace : Rows P (d:=d) p L R C B out) (s : Streams Reg)
    (left : s .left=rawRows L) (right : s .right=rawRows R)
    (count : s .count=rawRows C) (backup : s .backup=rawRows B) : Exec P boot (start p) s out := by
  induction trace generalizing s with
  | leftEnd h => exact empty P boot _ s (h ▸ left)
  | leftStop h cmd =>
    apply whole P boot _ s (h ▸ left)
    rw [cmd]; rfl
  | leftNext h cmd _ ih =>
    apply whole P boot _ s (h ▸ left)
    rw [cmd,h]
    apply ih <;> simp [left,right,count,backup]
  | rightEnd h => exact empty P boot _ s (h ▸ right)
  | rightStop h cmd =>
    apply whole P boot _ s (h ▸ right)
    rw [cmd]; rfl
  | rightNext h cmd _ ih =>
    apply whole P boot _ s (h ▸ right)
    rw [cmd,h]
    apply ih <;> simp [left,right,count,backup]
  | countEnd h => exact empty P boot _ s (h ▸ count)
  | countStop h cmd =>
    apply whole P boot _ s (h ▸ count)
    rw [cmd]; rfl
  | countNext h cmd _ ih =>
    apply whole P boot _ s (h ▸ count)
    rw [cmd,h]
    apply ih <;> simp [left,right,count,backup]
  | backupEnd h => exact empty P boot _ s (h ▸ backup)
  | backupStop h cmd =>
    apply whole P boot _ s (h ▸ backup)
    rw [cmd]; rfl
  | backupNext h cmd _ ih =>
    apply whole P boot _ s (h ▸ backup)
    rw [cmd,h]
    apply ih <;> simp [left,right,count,backup]

theorem rows_answer {P : Driver Q} {boot : Q} (F : CNF (Fin d)) {b : Bool}
    (h : Rows P boot F F F F b) : ordinary P boot (HistoryCNF.serialize F)=b := by
  obtain ⟨_,run⟩ := rows_aux boot h (initial (HistoryCNF.serialize F)) rfl rfl rfl rfl
  exact output_of_run _ run

end PhysicalPnp.FixedSearch.DotGreedyReader
