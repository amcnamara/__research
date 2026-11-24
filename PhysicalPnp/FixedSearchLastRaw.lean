import PhysicalPnp.FixedSearchLastScanner
import PhysicalPnp.BinarySATRaw

/-! On a correctly framed file, the program compares the exact binary
digit strings of the stored first name and each later literal. -/
namespace PhysicalPnp.FixedSearch.Last

open PhysicalPnp.BinarySATRaw
open private frame from PhysicalPnp.HistoryCNF

def lastClause (key : Word) (c : List Literal) (initial : Bool) :=
  c.foldl (fun b l=>if l.1=key then l.2 else b) initial

def rawLast (key : Word) (F : Formula) (initial : Bool) :=
  F.foldl (fun b c=>lastClause key c b) initial

private def bytes (x : Word) (tail : List Mark) := x.map Mark.bit ++ tail
private def nameBytes (x : Word) (tail : List Mark) := bytes (digitsCode x) tail
private def clauseBytes (c : List Literal) (tail : List Mark) := bytes (clauseCode c) tail
private def fileBytes (cs : Formula) (tail : List Mark) := bytes (code cs) tail

@[simp] private theorem name_nil (tail : List Mark) : nameBytes [] tail=.bit false::tail := rfl
@[simp] private theorem name_cons (b : Bool) (bs : Word) (tail : List Mark) :
    nameBytes (b::bs) tail=.bit true::.bit b::nameBytes bs tail := rfl
@[simp] private theorem clause_nil (tail : List Mark) : clauseBytes [] tail=.bit false::tail := rfl
@[simp] private theorem clause_cons (ds : Word) (sign : Bool) (cs : List Literal) (tail : List Mark) :
    clauseBytes ((ds,sign)::cs) tail=.bit true::.bit sign::nameBytes ds (clauseBytes cs tail) := by
  simp [clauseBytes,bytes,clauseCode,nameBytes,frame,literalCode,List.append_assoc]
@[simp] private theorem file_nil (tail : List Mark) : fileBytes [] tail=.bit false::tail := rfl
@[simp] private theorem file_cons (c : List Literal) (cs : Formula) (tail : List Mark) :
    fileBytes (c::cs) tail=.bit true::clauseBytes c (fileBytes cs tail) := by
  simp [fileBytes,bytes,code,clauseBytes,frame,List.append_assoc]

private theorem scanName (a b : Word) (tail stored other : List Mark) (last sign good ans : Bool)
    (rest : ∀p,Halts (.clause (if good && decide (a=b) then sign else last)) ⟨tail,stored,p⟩ ans) :
    Halts (.name last sign good) ⟨nameBytes a tail,stored,nameBytes b other⟩ ans := by
  induction a generalizing b good with
  | nil =>
    cases b with
    | nil =>
      apply takeStep (e:=.one) (q':=.clause (if good then sign else last))
      · simp [action,Function.comp_apply,view,BinarySATWindows.window]
      · simpa [applyEdit] using rest (nameBytes [] other)
    | cons v vs =>
      apply takeStep (e:=.one) (q':=.clause last)
      · simp [action,Function.comp_apply,view,BinarySATWindows.window]
      · simpa [applyEdit] using rest (nameBytes (v::vs) other)
  | cons u us ih =>
    cases b with
    | nil =>
      apply takeStep (e:=.digit false) (q':=.name last sign false)
      · simp [action,Function.comp_apply,view,BinarySATWindows.window,part]
      · change Halts (.name last sign false) ⟨nameBytes us tail,stored,nameBytes [] other⟩ ans
        exact ih [] false (fun p=>by simpa using rest p)
    | cons v vs =>
      apply takeStep (e:=.digit true) (q':=.name last sign (good && (v==u)))
      · simp [action,Function.comp_apply,view,BinarySATWindows.window,part]
      · change Halts (.name last sign (good && (v==u))) ⟨nameBytes us tail,stored,nameBytes vs other⟩ ans
        apply ih
        intro p
        cases u <;> cases v <;> cases good <;> simpa using rest p

private theorem scanClause (key : Word) (c : List Literal) (last : Bool) (tail keyTail cmp : List Mark)
    (ans : Bool) (rest : ∀p,Halts (.top (lastClause key c last)) ⟨tail,nameBytes key keyTail,p⟩ ans) :
    Halts (.clause last) ⟨clauseBytes c tail,nameBytes key keyTail,cmp⟩ ans := by
  induction c generalizing last cmp with
  | nil =>
    apply takeStep (q':=.top last) (e:=.one)
    · rfl
    · exact rest cmp
  | cons l ls ih =>
    rcases l with ⟨ds,sign⟩
    rw [clause_cons]
    apply takeStep (q':=.name last sign true) (e:=.resetCmp) rfl
    apply scanName
    intro p
    apply ih
    intro q
    simpa [lastClause] using rest q

private theorem scanFormula (key : Word) (F : Formula) (last : Bool) (tail keyTail cmp : List Mark) :
    Halts (.top last) ⟨fileBytes F tail,nameBytes key keyTail,cmp⟩ (!(rawLast key F last)) := by
  induction F generalizing last cmp with
  | nil => exact stopped rfl
  | cons c cs ih =>
    rw [file_cons]
    apply takeStep (q':=.clause last) (e:=.one) rfl
    apply scanClause
    exact fun p=>ih (lastClause key c last) p

/-- The first literal provides an address even when the name has no digits.
The scanner handles empty later clauses, repeated names and arbitrary signs. -/
theorem raw_predicts (key : Word) (F : Formula) :
    let x := code ([(key,false)] :: F)
    (machine.run (machine.initial x []) (clock.eval x.length)).control=.halt (!(rawLast key F false)) := by
  let tail := fileBytes F [.delimiter]
  let keyTail := .bit false::tail
  let original := fileBytes ([(key,false)]::F) [.delimiter]
  have scanning : Halts .start ⟨original,original,original⟩ (!(rawLast key F false)) := by
    have shape : original=.bit true::.bit true::.bit false::nameBytes key keyTail := by
      simp [original,keyTail,tail]
    rw [shape]
    apply takeStep (q':=.first) (e:=.two) rfl
    apply takeStep (q':=.name false false true) (e:=.saveKey) rfl
    apply scanName
    intro p
    simp only [ite_self]
    change Halts (.clause false) ⟨.bit false::tail,nameBytes key keyTail,p⟩ _
    apply takeStep (q':=.top false) (e:=.one) rfl
    exact scanFormula key F false [.delimiter] keyTail p
  obtain ⟨t,actually⟩:=scanning
  apply within (t:=t)
  have same : view ⟨original,original,original⟩ = fun _=>BinarySATCursors.raw (code ([(key,false)] :: F)) [] := by
    funext r; cases r <;> rfl
  exact same ▸ actually

end PhysicalPnp.FixedSearch.Last
