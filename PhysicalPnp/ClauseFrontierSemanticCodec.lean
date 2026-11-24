import PhysicalPnp.ClauseFrontierSemantic

/-! Stream the guarded copy directly from the binary spelling. A finite syntax scan
selects a known equal-child file for malformed input, retaining the shared public witness. -/
namespace PhysicalPnp.ClauseFrontierSemantic

open BinarySATRaw (code clauseCode literalCode digitsCode)
open private frame from PhysicalPnp.HistoryCNF

inductive Phase | top | clause | sign | tag | digit | done | bad deriving DecidableEq, Fintype

def next : Phase→Bool→Phase
  | .top,b => if b then .clause else .done
  | .clause,b => if b then .sign else .top
  | .sign,_ => .tag
  | .tag,b => if b then .digit else .clause
  | .digit,_ => .tag
  | .done,_ | .bad,_ => .bad

def finish (q : Phase) : Word→Phase
  | []=>q
  | b::bs=>finish (next q b) bs

private def Spelled : Phase→Word→Prop
  | .top,w => ∃ R,w=code R
  | .clause,w => ∃ c R,w=clauseCode c++code R
  | .sign,w => ∃ l c R,w=literalCode l++clauseCode c++code R
  | .tag,w => ∃ ds c R,w=digitsCode ds++clauseCode c++code R
  | .digit,w => ∃ b ds c R,w=b::(digitsCode ds++clauseCode c++code R)
  | .done,w => w=[]
  | .bad,_ => False

private theorem spelled_prev (q : Phase) (b : Bool) (x : Word)
    (h : Spelled (next q b) x) : Spelled q (b::x) := by
  cases q with
  | top =>
    cases b
    · obtain rfl : x=[] := h
      exact ⟨[],rfl⟩
    · obtain ⟨c,R,rfl⟩:=h
      exact ⟨c::R,rfl⟩
  | clause =>
    cases b
    · obtain ⟨R,rfl⟩:=h
      exact ⟨[],R,rfl⟩
    · obtain ⟨l,c,R,rfl⟩:=h
      exact ⟨l::c,R,by simp [clauseCode,frame]⟩
  | sign =>
    obtain ⟨ds,c,R,rfl⟩:=h
    exact ⟨(ds,b),c,R,rfl⟩
  | tag =>
    cases b
    · obtain ⟨c,R,rfl⟩:=h
      exact ⟨[],c,R,rfl⟩
    · obtain ⟨v,ds,c,R,rfl⟩:=h
      exact ⟨v::ds,c,R,rfl⟩
  | digit =>
    obtain ⟨ds,c,R,rfl⟩:=h
    exact ⟨b,ds,c,R,rfl⟩
  | done | bad => exact h.elim

private theorem finish_spelled (q : Phase) (x : Word) (ok : finish q x=.done) : Spelled q x := by
  induction x generalizing q with
  | nil=>change q=.done at ok; subst q; rfl
  | cons b bs ih=>exact spelled_prev q b bs (ih _ ok)

/-- Add the bypass at row start and a low one digit to every old name. -/
def packet : Phase→Bool→Word
  | .top,true=>[true,true,true,false]
  | .sign,b=>[b,true,true]
  | _,b=>[b]

def stream (q : Phase) : Word→Word
  | []=>[]
  | b::bs=>packet q b++stream (next q b) bs

private theorem digits (ds tail : Word) :
    finish .tag (digitsCode ds++tail)=finish .clause tail ∧
    stream .tag (digitsCode ds++tail)=digitsCode ds++stream .clause tail := by
  induction ds with
  | nil => exact ⟨rfl,rfl⟩
  | cons b ds ih =>
    change finish .tag (digitsCode ds++tail)=_ ∧
      true::b::stream .tag (digitsCode ds++tail)=true::b::(digitsCode ds++stream .clause tail)
    exact ⟨ih.1,congrArg (fun w=>true::b::w) ih.2⟩

private theorem signed (l : BinarySATRaw.Literal) (tail : Word) :
    finish .sign (literalCode l++tail)=finish .clause tail ∧
    stream .sign (literalCode l++tail)=literalCode (true::l.1,l.2)++stream .clause tail := by
  exact ⟨(digits l.1 tail).1,congrArg (fun w=>l.2::true::true::w) (digits l.1 tail).2⟩

private theorem literals (c : List BinarySATRaw.Literal) (tail : Word) :
    finish .clause (clauseCode c++tail)=finish .top tail ∧
    stream .clause (clauseCode c++tail)=clauseCode (c.map (fun l=>(true::l.1,l.2)))++stream .top tail := by
  induction c with
  | nil=>exact ⟨rfl,rfl⟩
  | cons l c ih =>
    change finish .sign ((literalCode l++clauseCode c)++tail)=_ ∧
      true::stream .sign ((literalCode l++clauseCode c)++tail)=
      true::((literalCode (true::l.1,l.2)++clauseCode _)++stream .top tail)
    simp only [List.append_assoc,(signed l _).1,(signed l _).2,ih.1,ih.2,and_self]

theorem stream_code (R : BinarySATRaw.Formula) :
    finish .top (code R)=.done ∧ stream .top (code R)=code (TotalWitnessBit.Guard.guarded false R) := by
  induction R with
  | nil=>exact ⟨rfl,rfl⟩
  | cons c cs ih=>
    change finish .clause (clauseCode c++code cs)=_ ∧
      true::true::true::false::stream .clause (clauseCode c++code cs)=
      true::true::true::false::(clauseCode _++code (TotalWitnessBit.Guard.guarded false cs))
    simp only [(literals c _).1,(literals c _).2,ih.1,ih.2,and_self]

theorem wellformed (x : Word) : finish .top x=.done ↔ ∃R,x=code R :=
  ⟨finish_spelled .top x,fun ⟨R,h⟩=>h ▸ (stream_code R).1⟩

def header : Word := true::clauseCode guardRow

/-- The fallback uses one empty source row, whose false cofactor needs the bypass. -/
def reduce (x : Word) : Word :=
  if finish .top x=.done then header++stream .top x else output [[]]

theorem reduce_code (R : BinarySATRaw.Formula) : reduce (code R)=output R := by
  simp only [reduce,(stream_code R).1,if_true,(stream_code R).2]
  rfl

theorem reduce_bad (x : Word) (bad : HistoryCNF.parse x=none) : reduce x=output [[]] := by
  apply if_neg
  rintro ok
  obtain ⟨R,rfl⟩:=(wellformed x).mp ok
  simp [BinarySATRaw.parse_code] at bad

theorem image (x : Word) :
    ∃R,reduce x=output R ∧ (HistoryCNF.BinarySAT x ↔ ∃a,(BinarySATRaw.meaning R).eval a=true) := by
  cases h:HistoryCNF.parse x with
  | none => exact ⟨[[]],reduce_bad x h,by simp [HistoryCNF.BinarySAT,h,BinarySATRaw.meaning]⟩
  | some F =>
    obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff ..).1 h
    exact ⟨R,reduce_code R,by simp [HistoryCNF.BinarySAT,h]⟩

private theorem packet_length (q : Phase) (b : Bool) : (packet q b).length≤4 := by
  cases q <;> cases b <;> decide

theorem stream_bound (q : Phase) (x : Word) : (stream q x).length≤4*x.length := by
  induction x generalizing q with
  | nil=>simp [stream]
  | cons b bs ih=>
    have := packet_length q b
    have := ih (next q b)
    simp only [stream,List.length_append,List.length_cons]
    omega

theorem reduce_size (x : Word) : (reduce x).length≤4*x.length+18 := by
  unfold reduce
  split
  · rw [List.length_append]
    have := stream_bound .top x
    have : header.length=12 := by decide
    omega
  · have : (output [[]]).length≤18 := by decide
    omega

end PhysicalPnp.ClauseFrontierSemantic
