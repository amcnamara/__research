import PhysicalPnp.HistoryCNF

/-! The public parser accepts arbitrary finite binary digit lists for
indices, including leading high zeroes. This grammar retains the exact
input spelling of each literal. -/
namespace PhysicalPnp.BinarySATRaw

open Std.Sat
open private frame unframeFuel unframe readBit readLiteral unframe_frame from PhysicalPnp.HistoryCNF

abbrev Literal := Word × Bool
abbrev Formula := List (List Literal)
def digitsCode (s : Word) := frame (fun b => [b]) s
def literalCode (x : Literal) := x.2 :: digitsCode x.1
def clauseCode (c : List Literal) := frame literalCode c
def code (F : Formula) := frame clauseCode F
def value (x : Literal) := (x.1.foldr Nat.bit 0,x.2)
def meaning (F : Formula) : CNF ℕ := F.map (List.map value)

private theorem frame_decode (emit : β→Word) (decode : β→α) (reader : Word→Option (α×Word))
    (ok : ∀ b tail,reader (emit b++tail)=some (decode b,tail)) (bs : List β) (tail : Word) :
    unframe reader (frame emit bs++tail)=some (bs.map decode,tail) := by
  have enough (ys : List β) : ys.length<(frame emit ys).length := by
    induction ys with
    | nil => simp [frame]
    | cons b ys ih => simp [frame]; omega
  have restore (ys : List β) (fuel : ℕ) (h : ys.length<fuel) :
      unframeFuel reader fuel (frame emit ys++tail)=some (ys.map decode,tail) := by
    induction ys generalizing fuel with
    | nil => cases fuel <;> simp_all [frame,unframeFuel]
    | cons b ys ih =>
      cases fuel with
      | zero => omega
      | succ fuel =>
        simp only [frame,List.cons_append,List.append_assoc,unframeFuel,ok]
        simp [ih fuel (by simp at h; omega)]
  exact restore bs _ (by simp; have := enough bs; omega)

private theorem frame_cover (emit : β→Word) (decode : β→α) (reader : Word→Option (α×Word))
    (ok : ∀ input y tail,reader input=some (y,tail) → ∃ b,input=emit b++tail ∧ decode b=y)
    (input : Word) (ys : List α) (tail : Word) (fuel : ℕ) (h : unframeFuel reader fuel input=some (ys,tail)) :
    ∃ bs,input=frame emit bs++tail ∧ bs.map decode=ys := by
  induction fuel generalizing input ys tail with
  | zero => simp [unframeFuel] at h
  | succ fuel ih =>
    rcases input with _|⟨bit,xs⟩
    · simp [unframeFuel] at h
    cases bit
    · simp only [unframeFuel,Option.some.injEq,Prod.mk.injEq] at h
      exact ⟨[],by simp [frame,h.2],h.1⟩
    · cases head : reader xs with
      | none => simp [unframeFuel,head] at h
      | some y =>
        rcases y with ⟨y,rest⟩
        cases next : unframeFuel reader fuel rest with
        | none => simp [unframeFuel,head,next] at h
        | some zs =>
          rcases zs with ⟨zs,ts⟩
          simp [unframeFuel,head,next] at h
          obtain ⟨b,raw,eq⟩ := ok xs y rest head
          obtain ⟨bs,remaining,mapped⟩ := ih rest zs ts next
          exact ⟨b::bs,by simp [frame,raw,remaining,h.2],by simp [eq,mapped,h.1]⟩

private theorem literal_decode (b : Literal) (tail : Word) :
    readLiteral (literalCode b++tail)=some (value b,tail) := by
  have round := unframe_frame (fun x : Bool => [x]) readBit (fun _ _ => rfl) b.1 tail
  simp [readLiteral,literalCode,digitsCode,value,round]

private theorem literal_cover (input : Word) (y : ℕ×Bool) (tail : Word)
    (h : readLiteral input=some (y,tail)) : ∃ b,input=literalCode b++tail ∧ value b=y := by
  rcases input with _ | ⟨sign,xs⟩
  · simp [readLiteral] at h
  cases vals : unframe readBit xs with
  | none => simp [readLiteral,vals] at h
  | some dv =>
    rcases dv with ⟨ds,rest⟩
    simp [readLiteral,vals] at h
    have one (w : Word) (b : Bool) (r : Word) (ok : readBit w=some (b,r)) : ∃ z,w=[z]++r ∧ id z=b := by
      cases w <;> simp_all [readBit]
    obtain ⟨ls,raw,eq⟩ := frame_cover (fun x : Bool => [x]) id readBit one xs ds rest xs.length vals
    simp only [List.map_id] at eq
    exact ⟨(ls,sign),by simp [literalCode,digitsCode,raw,h.2],by simp [value,eq,h.1]⟩

theorem parse_code (F : Formula) : HistoryCNF.parse (code F)=some (meaning F) := by
  have inside := frame_decode literalCode value readLiteral literal_decode
  have outer := frame_decode clauseCode (List.map value) (unframe readLiteral) inside F []
  simp only [List.append_nil] at outer
  simp only [HistoryCNF.parse,code,outer,meaning]

theorem parse_iff (input : Word) (f : CNF ℕ) :
    HistoryCNF.parse input=some f ↔ ∃ F : Formula,input=code F ∧ meaning F=f := by
  constructor
  · intro parsed
    cases raw : unframe (unframe readLiteral) input with
    | none => simp [HistoryCNF.parse,raw] at parsed
    | some z =>
      rcases z with ⟨clauses,tail⟩
      cases tail with
      | cons b bs => simp [HistoryCNF.parse,raw] at parsed
      | nil =>
        simp only [HistoryCNF.parse,raw,Option.some.injEq] at parsed
        have cover (w : Word) (c : List (ℕ×Bool)) (t : Word) (h : unframe readLiteral w=some (c,t)) :=
          frame_cover literalCode value readLiteral literal_cover w c t w.length h
        obtain ⟨F,inputEq,formulaEq⟩ := frame_cover clauseCode (List.map value) (unframe readLiteral) cover input clauses [] input.length raw
        exact ⟨F,by simpa [code] using inputEq,formulaEq.trans parsed⟩
  · rintro ⟨F,rfl,rfl⟩
    exact parse_code F

end PhysicalPnp.BinarySATRaw
