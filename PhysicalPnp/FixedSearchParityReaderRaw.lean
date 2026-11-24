import PhysicalPnp.FixedSearchParityReaderMachine
import PhysicalPnp.FixedSearchLast

/-! The cursor program follows the real CNF frames and compares every
name with the first one digit by digit. Its typed description is a
fold over the signed rows on the canonical writer. -/
namespace PhysicalPnp.FixedSearch.ParityReader

open Last (Snap view applyEdit part)
open BinarySATRaw (Literal Formula code)
open Std.Sat (CNF)
open private bytes nameBytes clauseBytes fileBytes name_nil name_cons clause_nil clause_cons
  file_nil file_cons from PhysicalPnp.FixedSearchLastRaw
open private spelling spelled written same_name from PhysicalPnp.FixedSearchLast

def token [DecidableEq A] (key : A) (st : Acc×Slot) (l : A×Bool) :=
  acceptLiteral st l.2 (decide (l.1=key))

def row [DecidableEq A] (key : A) (acc : Acc) (c : List (A×Bool)) :=
  (c.foldl (token key) (acc,.first)).1

def summarize [DecidableEq A] (key : A) (F : List (List (A×Bool))) (acc : Acc) :=
  F.foldl (row key) acc

private theorem scanName (a b : Word) (tail stored other : List Mark) (st : Acc×Slot) (sign good ans : Bool)
    (rest : ∀p,Halts (.clause (acceptLiteral st sign (good && decide (a=b)))) ⟨tail,stored,p⟩ ans) :
    Halts (.name st sign good) ⟨nameBytes a tail,stored,nameBytes b other⟩ ans := by
  induction a generalizing b good with
  | nil =>
    cases b with
    | nil =>
      apply takeStep (e:=.one) (q':=.clause (acceptLiteral st sign good))
      · simp [action,Function.comp_apply,view,BinarySATWindows.window]
      · simpa [applyEdit] using rest (nameBytes [] other)
    | cons v vs =>
      apply takeStep (e:=.one) (q':=.clause (acceptLiteral st sign false))
      · simp [action,Function.comp_apply,view,BinarySATWindows.window]
      · simpa [applyEdit] using rest (nameBytes (v::vs) other)
  | cons u us ih =>
    cases b with
    | nil =>
      apply takeStep (e:=.digit false) (q':=.name st sign false)
      · simp [action,Function.comp_apply,view,BinarySATWindows.window,part]
      · change Halts (.name st sign false) ⟨nameBytes us tail,stored,nameBytes [] other⟩ ans
        exact ih [] false (fun p=>by simpa using rest p)
    | cons v vs =>
      apply takeStep (e:=.digit true) (q':=.name st sign (good && (v==u)))
      · simp [action,Function.comp_apply,view,BinarySATWindows.window,part]
      · change Halts (.name st sign (good && (v==u))) ⟨nameBytes us tail,stored,nameBytes vs other⟩ ans
        apply ih
        intro p
        cases u <;> cases v <;> cases good <;> simpa using rest p

private theorem scanClause (key : Word) (c : List Literal) (st : Acc×Slot) (tail keyTail cmp : List Mark)
    (ans : Bool) (rest : ∀p,Halts (.top (c.foldl (token key) st).1) ⟨tail,nameBytes key keyTail,p⟩ ans) :
    Halts (.clause st) ⟨clauseBytes c tail,nameBytes key keyTail,cmp⟩ ans := by
  induction c generalizing st cmp with
  | nil =>
    apply takeStep (q':=.top st.1) (e:=.one) rfl
    exact rest cmp
  | cons l ls ih =>
    rcases l with ⟨ds,sign⟩
    rw [clause_cons]
    apply takeStep (q':=.name st sign true) (e:=.resetCmp) rfl
    apply scanName
    intro p
    simp only [Bool.true_and]
    exact ih (token key st (ds,sign)) p rest

private theorem scanFormula (key : Word) (F : Formula) (acc : Acc) (tail keyTail cmp : List Mark) :
    Halts (.top acc) ⟨fileBytes F tail,nameBytes key keyTail,cmp⟩ (summarize key F acc).parity := by
  induction F generalizing acc cmp with
  | nil => exact stopped rfl
  | cons c cs ih =>
    rw [file_cons]
    apply takeStep (q':=.clause (acc,.first)) (e:=.one) rfl
    apply scanClause
    exact fun p=>ih (row key acc c) p

theorem raw_predicts (key : Word) (F : Formula) :
    let x := code ([(key,false)]::F)
    (machine.run (machine.initial x []) (clock.eval x.length)).control=.halt (summarize key F ⟨false,false⟩).parity := by
  let tail := fileBytes F [.delimiter]
  let keyTail := .bit false::tail
  let original := fileBytes ([(key,false)]::F) [.delimiter]
  have scanning : Halts .start ⟨original,original,original⟩ (summarize key F ⟨false,false⟩).parity := by
    have shape : original=.bit true::.bit true::.bit false::nameBytes key keyTail := by
      simp [original,keyTail,tail]
    rw [shape]
    apply takeStep (q':=.first) (e:=.two) rfl
    apply takeStep (q':=.name (⟨false,false⟩,.first) false true) (e:=.saveKey) rfl
    apply scanName
    intro p
    rw [show (true && decide (key=key))=true by simp]
    change Halts (.clause (acceptLiteral (⟨false,false⟩,.first) false true)) ⟨.bit false::tail,nameBytes key keyTail,p⟩ _
    apply takeStep (q':=.top ⟨false,false⟩) (e:=.one) rfl
    exact scanFormula key F ⟨false,false⟩ [.delimiter] keyTail p
  obtain ⟨t,actually⟩ := scanning
  apply within (t:=t)
  have same : view ⟨original,original,original⟩=fun _=>BinarySATCursors.raw (code ([(key,false)]::F)) [] := by
    funext r; cases r <;> rfl
  exact same ▸ actually

private theorem spelled_fold (i : Fin d) (c : CNF.Clause (Fin d)) (st : Acc×Slot) :
    (spelling c).foldl (token i.val.bits) st=c.foldl (token i) st := by
  simp [spelling,List.foldl_map,token,same_name]
  rfl

theorem typed_predicts (i : Fin d) (F : CNF (Fin d)) :
    let x := HistoryCNF.serialize ([(i,false)]::F)
    (machine.run (machine.initial x []) (clock.eval x.length)).control=.halt (summarize i F ⟨false,false⟩).parity := by
  have raw := raw_predicts i.val.bits (spelled F)
  change (machine.run (machine.initial (code (spelled ([(i,false)]::F))) [])
    (clock.eval (code (spelled ([(i,false)]::F))).length)).control=_ at raw
  rw [written] at raw
  simpa only [summarize,spelled,List.foldl_map,row,spelled_fold] using raw

end PhysicalPnp.FixedSearch.ParityReader
