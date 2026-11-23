import PhysicalPnp.ClauseParityVerifier

/-! The complete eight-clause ternary cube is inconsistent. Duplicating
the clause excluding 011 in place of the one excluding 010 leaves exactly
the named nonconstant witness. Only one input polarity bit changes. -/

namespace PhysicalPnp.ClauseOverlapCube

open LocalReferenceSpin (Formula)
open Std.Sat (CNF)
open private emitFormula emitLiteral frame from PhysicalPnp.HistoryCNF

/-- Variable zero is the leftmost bit in the printed three-bit rows. -/
def row (j : ℕ) (i : Fin 3) := j.testBit (2-i.val)

def clause (j : ℕ) : CNF.Clause (Fin 3) := List.ofFn fun i=>(i,!(row j i))

def formula (spare : Bool) : Formula 3 :=
  (List.range 8).map fun j=>clause (if spare && (j==2) then 3 else j)

theorem unique (spare : Bool) (x : Fin 3→Bool) :
    (formula spare).eval x=true ↔ spare=true ∧ x=row 2 := by
  revert spare x
  decide

theorem constants_fail : ∀spare b,(formula spare).eval (fun _=>b)=false := by decide

theorem shape (spare : Bool) :
    (formula spare).map (List.map Prod.fst)=List.replicate 8 [0,1,2] := by
  cases spare <;> decide

def word (spare : Bool) := HistoryCNF.serialize (formula spare)

private def spelling : ℕ→List Bool
  | 0=>[]
  | 1=>[true]
  | _=>[false,true]

private def testWord (spare : Bool) :=
  frame (fun c : CNF.Clause (Fin 3)=>frame (fun l=>
    l.2::frame (fun b=>[b]) (spelling l.1.val)) c) (formula spare)

private theorem print_eq (spare : Bool) : word spare=testWord spare := by
  have digits (i : Fin 3) : i.val.bits=spelling i.val := by
    fin_cases i
    · exact Nat.zero_bits
    · exact Nat.one_bits
    · exact (Nat.bit0_bits 1 (by decide)).trans (congrArg (false::·) Nat.one_bits)
  have clause_eq (c : CNF.Clause (Fin 3)) : frame emitLiteral (c.relabel Fin.val)=
      frame (fun l : Fin 3×Bool=>l.2::frame (fun b=>[b]) (spelling l.1.val)) c := by
    induction c with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨i,b⟩
      simp only [CNF.Clause.relabel,List.map_cons,frame,emitLiteral,digits] at ih ⊢
      rw [ih]
  unfold word HistoryCNF.serialize emitFormula testWord
  generalize formula spare=F
  induction F with
  | nil => rfl
  | cons c F ih =>
    simp only [CNF.relabel,List.map_cons,frame,clause_eq] at ih ⊢
    rw [ih]

set_option maxRecDepth 8192 in
theorem matched : (word true).length=(word false).length ∧
    ((word true).zipWith (·!=·) (word false)).count true=1 := by
  rw [print_eq,print_eq]
  decide

theorem raw (spare : Bool) : HistoryCNF.BinarySAT (word spare) ↔ spare=true := by
  rw [word,HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨x,h⟩=>((unique spare x).mp h).1,fun h=>⟨_,(unique spare (row 2)).mpr ⟨h,rfl⟩⟩⟩

end PhysicalPnp.ClauseOverlapCube
