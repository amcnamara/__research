import PhysicalPnp.AnchoredWordControlShape

/-! The two serialized formulas for one target differ at exactly one literal
polarity. Their common suffix includes the address of that literal. -/
namespace PhysicalPnp.AnchoredWordControl

open Std.Sat (CNF)
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

private def initialRows (t : Bits (n+3)) : CNF (Fin (n+3)) :=
  List.ofFn (fun i : Fin (n+2) => row t false (.exit false i)) ++
  List.ofFn (fun i : Fin (n+2) => row t false (.exit true i)) ++ [row t false (.terminal true)]

private theorem formula_tail (t : Bits (n+3)) (live : Bool) :
    formula t live=initialRows t ++ [row t live (.terminal false)] := by
  simp [formula,tags,initialRows,List.append_assoc,List.map_ofFn,Function.comp_def,row,spelling]

private def lastLiterals (t : Bits (n+3)) : CNF.Clause (Fin (n+3)) :=
  (List.finRange (n+1)).map fun j => (j.succ.succ,!(t j.succ.succ))

private theorem terminal_tail (t : Bits (n+3)) (live : Bool) : row t live (.terminal false)=
    (0,!(t 0)) :: (1,if live then t 1 else !(t 1)) :: lastLiterals t := by
  have full : (List.finRange (n+3)).take (n+3)=List.finRange (n+3) := List.take_of_length_le (by simp)
  have one : (0 : Fin (n+2)).succ=(1:Fin (n+3)) := Fin.ext (by simp)
  have rest (j : Fin (n+1)) : j.succ.succ ≠ (1 : Fin (n+3)) := by
    intro eq
    have eq' := congrArg Fin.val eq
    simp [Fin.val_succ] at eq'
  rw [row,wordClause]; simp only [width,full]
  rw [List.finRange_succ (n:=n+2),List.finRange_succ (n:=n+1)]
  cases live <;> simp [spelling,toggle,lastLiterals,List.map_map,Function.comp_def,one,rest]

private def headers (F : CNF (Fin d)) : Word :=
  F.flatMap fun c => true :: frame emitLiteral (c.relabel Fin.val)

private theorem serialize_append (F G : CNF (Fin d)) :
    HistoryCNF.serialize (F++G)=headers F ++ HistoryCNF.serialize G := by
  induction F with
  | nil => rfl
  | cons c F ih =>
    change true :: (frame emitLiteral (c.relabel Fin.val) ++ HistoryCNF.serialize (F++G))=_
    simp [headers,List.append_assoc,ih]

/-- Exact common prefix and suffix in the original serialized payload. -/
theorem one_bit (t : Bits (n+3)) : ∃front back : Word,∀live : Bool,
    file t live=front ++ (if live then t 1 else !(t 1)) :: back := by
  let front := headers (initialRows t) ++ [true,true] ++ emitLiteral (0,!(t 0)) ++ [true]
  let back := frame (fun b => [b]) (1:ℕ).bits ++ frame emitLiteral ((lastLiterals t).relabel Fin.val) ++ [false]
  refine ⟨front,back,fun live => ?_⟩
  rw [file,formula_tail,serialize_append,terminal_tail]
  simp [front,back,HistoryCNF.serialize,emitFormula,frame,emitLiteral,CNF.relabel,CNF.Clause.relabel,List.append_assoc]

end PhysicalPnp.AnchoredWordControl
