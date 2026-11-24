import PhysicalPnp.FixedSearchDotFirstReader

/-! A proof rule for one complete numerical CNF row. It accounts for the
individual name digits, both framing terminators, and which cursor is used. -/
namespace PhysicalPnp.FixedSearch.DotFirstReader

open Std.Sat (CNF)
open BinarySATCursors (Streams)
open private emitLiteral emitFormula frame from PhysicalPnp.HistoryCNF

def summary (c : CNF.Clause α) : Info := (c.map Prod.snd).foldl addSign .empty

/-- The current row is removed only from the cursor named by the active phase. -/
inductive Rows {d : ℕ} : Phase → CNF (Fin d) → CNF (Fin d) → Bool → Prop where
  | leftEnd (h : side p = false) : Rows p [] R false
  | rightEnd (h : side p = true) : Rows p L [] false
  | leftStop (h : side p = false) (cmd : dispatch p (summary c) = .inl b) : Rows p (c::L) R b
  | rightStop (h : side p = true) (cmd : dispatch p (summary c) = .inl b) : Rows p L (c::R) b
  | leftNext (h : side p = false) (cmd : dispatch p (summary c) = .inr p') (rest : Rows p' L R b) :
      Rows p (c::L) R b
  | rightNext (h : side p = true) (cmd : dispatch p (summary c) = .inr p') (rest : Rows p' L R b) :
      Rows p L (c::R) b

def rawRows (F : CNF (Fin d)) := BinarySATCursors.raw (HistoryCNF.serialize F) []

private def place (atSide : Bool) (front other : List Mark) : Streams Bool :=
  fun r => if r = atSide then front else other

private def both (L R : CNF (Fin d)) : Streams Bool := fun r => if r then rawRows R else rawRows L

private theorem left_view (L R : CNF (Fin d)) :
    both L R = place false (rawRows L) (rawRows R) := by funext b; cases b <;> rfl

private theorem right_view (L R : CNF (Fin d)) :
    both L R = place true (rawRows R) (rawRows L) := by funext b; cases b <;> rfl

private def Exec (q : Mode) (s : Streams Bool) (b : Bool) := ∃ t, BinarySATCursors.Runs program q s t b

private def Follow : Bool ⊕ Mode → Streams Bool → Bool → Prop
  | .inl b, _, out => b = out
  | .inr q, s, out => Exec q s out

private theorem advance_place (b : Bool) (m : Mark) (xs other : List Mark) :
    BinarySATCursors.update (advance b) (place b (m::xs) other) = place b xs other := by
  funext j
  by_cases h : j=b <;> simp [BinarySATCursors.update, advance, place, h]

private theorem consume (q : Mode) (v : Bool) {xs other : List Mark} {out : Bool}
    (rest : Follow (onBit q v) (place (side q.1) xs other) out) :
    Exec q (place (side q.1) (.bit v::xs) other) out := by
  have atHead : BinarySATCursors.read (place (side q.1) (.bit v::xs) other) (side q.1) = .bit v := by
    simp [BinarySATCursors.read, place]
  cases h : onBit q v with
  | inl b =>
    rw [h] at rest
    exact ⟨1,.halt (by simp [program,atHead,h,show b=out from rest])⟩
  | inr r =>
    rw [h] at rest
    obtain ⟨t,done⟩ := rest
    refine ⟨t+1,BinarySATCursors.Runs.next (q':=r) (f:=advance (side q.1)) ?_ ?_⟩
    · simp [program,atHead,h]
    · rwa [advance_place]

private def marked (w : Word) (tail : List Mark) := w.map Mark.bit ++ tail

private theorem nameBits (p : Phase) (i : Info) (digits : Word) {tail other : List Mark} {out : Bool}
    (finish : Exec (p,.lits i) (place (side p) tail other) out) :
    Exec (p,.tag i) (place (side p) (marked (frame (fun b => [b]) digits) tail) other) out := by
  induction digits with
  | nil => exact consume (p,.tag i) false finish
  | cons bit ds ih => exact consume (p,.tag i) true (consume (p,.digit i) bit ih)

private theorem literals (p : Phase) (i : Info) (c : CNF.Clause ℕ) {tail other : List Mark} {out : Bool}
    (finish : Follow ((dispatch p ((c.map Prod.snd).foldl addSign i)).map id start)
      (place (side p) tail other) out) :
    Exec (p,.lits i) (place (side p) (marked (frame emitLiteral c) tail) other) out := by
  induction c generalizing i with
  | nil => exact consume (p,.lits i) false finish
  | cons lit cs ih =>
    rcases lit with ⟨k,b⟩
    have later := ih (addSign i b) finish
    have name := nameBits p (addSign i b) k.bits later
    have step := consume (p,.lits i) true (consume (p,.sign i) b name)
    simpa only [frame,emitLiteral,marked,List.cons_append,List.map_cons,List.map_append,List.append_assoc]
      using step

private theorem restRows (c : CNF.Clause (Fin d)) (F : CNF (Fin d)) :
    rawRows (c::F) = .bit true :: marked (frame emitLiteral (c.relabel Fin.val)) (rawRows F) := by
  simp [rawRows, marked, BinarySATCursors.raw, HistoryCNF.serialize, CNF.relabel, emitFormula, frame,
    List.map_append, List.append_assoc]

private theorem whole (p : Phase) (c : CNF.Clause (Fin d)) (F : CNF (Fin d)) (other : List Mark) (out : Bool)
    (h : Follow ((dispatch p (summary c)).map id start) (place (side p) (rawRows F) other) out) :
    Exec (start p) (place (side p) (rawRows (c::F)) other) out := by
  rw [restRows]
  apply consume (start p) true
  apply literals
  simpa only [summary, CNF.Clause.relabel, List.map_map, Function.comp_def] using h

theorem rows_run {p : Phase} {L R : CNF (Fin d)} {b : Bool} (h : Rows p L R b) :
    ∃ t, BinarySATCursors.Runs program (start p) (fun r => if r then rawRows R else rawRows L) t b := by
  change Exec (start p) (both L R) b
  induction h with
  | leftEnd h =>
    rw [left_view]
    nth_rw 1 [←h]
    exact consume _ false rfl
  | rightEnd h =>
    rw [right_view, ←h]
    exact consume _ false rfl
  | leftStop h cmd =>
    rw [left_view, ←h]
    apply whole
    rw [cmd]
    rfl
  | rightStop h cmd =>
    rw [right_view, ←h]
    apply whole
    rw [cmd]
    rfl
  | leftNext h cmd _ ih =>
    rw [left_view, ←h]
    apply whole
    rw [cmd,h]
    exact left_view .. ▸ ih
  | rightNext h cmd _ ih =>
    rw [right_view, ←h]
    apply whole
    rw [cmd,h]
    exact right_view .. ▸ ih

theorem rows_answer (F : CNF (Fin d)) (b : Bool) (h : Rows .boot F F b) :
    ordinary (HistoryCNF.serialize F) = b := by
  obtain ⟨t,done⟩ := rows_run h
  have eq : (fun r : Bool => if r then rawRows F else rawRows F) = initial (HistoryCNF.serialize F) := by
    funext r
    cases r <;> rfl
  exact output_of_run _ (eq ▸ done)

end PhysicalPnp.FixedSearch.DotFirstReader
