import PhysicalPnp.BinarySATRaw

/-! Streaming decoder for the original binary SAT grammar. Every framing
marker and digit is consumed once. Rows and formulas use reverse accumulators.
The decreasing length in the termination proof is erased by the compiler. -/
namespace PhysicalPnp.WiringStreamParse

open Std.Sat (CNF)
open BinarySATRaw (digitsCode literalCode clauseCode code value meaning)
open private frame from PhysicalPnp.HistoryCNF

/-- Digits arrive least significant first. A zero digit advances the bit index
without allocating an integer of that width, even on a padded name. -/
private def numeral : Word → ℕ → ℕ → Option (ℕ × Word)
  | false::tail, z, _ => some (z,tail)
  | true::b::tail, z, bitIndex => numeral tail (if b then z+(1 <<< bitIndex) else z) (bitIndex+1)
  | _, _, _ => none

private theorem numeral_code (ds tail : Word) (z bitIndex : ℕ) :
    numeral (digitsCode ds++tail) z bitIndex=some (z+2^bitIndex*ds.foldr Nat.bit 0,tail) := by
  induction ds generalizing z bitIndex with
  | nil => simp [digitsCode,frame,numeral]
  | cons b ds ih =>
    change numeral (digitsCode ds++tail) (if b then z+(1 <<< bitIndex) else z) (bitIndex+1)=_
    rw [ih]
    cases b <;> simp [Nat.bit,Nat.shiftLeft_eq,pow_succ] <;> ring

private theorem numeral_sound (w : Word) (z bitIndex v : ℕ) (tail : Word)
    (ok : numeral w z bitIndex=some (v,tail)) :
    ∃ ds, w=digitsCode ds++tail ∧ v=z+2^bitIndex*ds.foldr Nat.bit 0 := by
  match w with
  | [] => simp [numeral] at ok
  | false::rest =>
    obtain ⟨rfl,rfl⟩ := (Option.some.inj ok : (z,rest)=(v,tail))
    exact ⟨[],by simp [digitsCode,frame],by simp⟩
  | [true] => simp [numeral] at ok
  | true::b::rest =>
    obtain ⟨ds,wire,num⟩ := numeral_sound rest (if b then z+(1 <<< bitIndex) else z) (bitIndex+1) v tail ok
    refine ⟨b::ds,?_,?_⟩
    · rw [wire]; rfl
    · rw [num]; cases b <;> simp [Nat.bit,Nat.shiftLeft_eq,pow_succ] <;> ring

private def literal : Word → Option ((ℕ × Bool) × Word)
  | [] => none
  | sign::body => (numeral body 0 0).map fun (v,tail) => ((v,sign),tail)

private theorem literal_code (l : BinarySATRaw.Literal) (tail : Word) :
    literal (literalCode l++tail)=some (value l,tail) := by
  simp [literalCode,literal,numeral_code,value]

private theorem literal_sound (w : Word) (l : ℕ × Bool) (tail : Word)
    (ok : literal w=some (l,tail)) : ∃ t, w=literalCode t++tail ∧ value t=l := by
  rcases w with _|⟨s,rest⟩
  · simp [literal] at ok
  cases h : numeral rest 0 0 with
  | none => simp [literal,h] at ok
  | some p =>
    obtain ⟨v,left⟩ := p
    simp only [literal,h,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl⟩ := ok
    obtain ⟨ds,wire,num⟩ := numeral_sound rest 0 0 v left h
    exact ⟨(ds,s),by rw [wire]; rfl,by simp [value,num]⟩

private structure Reader (α : Type) where
  run : Word → Option (α × Word)
  short : ∀ w a tail, run w=some (a,tail) → tail.length≤w.length

private def soundReader (r : Word → Option (α × Word)) (emit : β → Word) (val : β → α)
    (sound : ∀ w a tail, r w=some (a,tail) → ∃ t, w=emit t++tail ∧ val t=a) : Reader α where
  run := r
  short w a tail ok := by obtain ⟨t,rfl,_⟩ := sound w a tail ok; simp

private def loop (r : Reader α) (w : Word) (rev : List α) : Option (List α × Word) :=
  match w with
  | [] => none
  | false::tail => some (rev.reverse,tail)
  | true::body =>
    match _read : r.run body with
    | none => none
    | some (a,tail) => loop r tail (a::rev)
termination_by w.length
decreasing_by have := r.short body a tail _read; simp; omega

private theorem loop_code (r : Reader α) (emit : β → Word) (val : β → α)
    (ok : ∀ t tail,r.run (emit t++tail)=some (val t,tail)) (xs : List β) (tail : Word) (rev : List α) :
    loop r (frame emit xs++tail) rev=some (rev.reverse++xs.map val,tail) := by
  induction xs generalizing rev with
  | nil => rw [show frame emit []++tail=false::tail by rfl,loop]; simp
  | cons x xs ih =>
    rw [show frame emit (x::xs)++tail=true::(emit x++(frame emit xs++tail)) by simp [frame],loop]
    split
    next miss => rw [ok] at miss; contradiction
    next a more hit =>
      have eq := Option.some.inj ((ok _ _).symm.trans hit)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp [ih,List.reverse_cons,List.append_assoc]

private theorem loop_sound (r : Reader α) (emit : β → Word) (val : β → α)
    (token : ∀ w a tail, r.run w=some (a,tail) → ∃ t, w=emit t++tail ∧ val t=a)
    (w : Word) (rev ys : List α) (tail : Word) (ok : loop r w rev=some (ys,tail)) :
    ∃ xs, w=frame emit xs++tail ∧ rev.reverse++xs.map val=ys := by
  match w with
  | [] => rw [loop] at ok; contradiction
  | false::rest =>
    rw [loop] at ok
    obtain ⟨rfl,rfl⟩ := (Option.some.injEq ..).mp ok
    exact ⟨[],by rfl,by simp⟩
  | true::body =>
    rw [loop] at ok
    split at ok
    next => contradiction
    next a next h =>
      obtain ⟨x,bodyEq,rfl⟩ := token body a next h
      obtain ⟨xs,nextEq,mapped⟩ := loop_sound r emit val token next (val x::rev) ys tail ok
      exact ⟨x::xs,by simp [frame,bodyEq,nextEq],by simpa [List.reverse_cons,List.append_assoc] using mapped⟩
termination_by w.length
decreasing_by
  simp_wf
  apply Nat.lt_succ_of_le
  exact r.short _ _ _ (by assumption)

private def literalReader := soundReader literal literalCode value literal_sound

private def clauseReader := soundReader (fun w => loop literalReader w []) clauseCode (List.map value)
  (fun w c tail ok => by
    obtain ⟨ls,h,m⟩ := loop_sound literalReader literalCode value literal_sound w [] c tail ok
    exact ⟨ls,h,by simpa using m⟩)

private theorem clause_code (c : List BinarySATRaw.Literal) (tail : Word) :
    clauseReader.run (clauseCode c++tail)=some (c.map value,tail) := by
  simpa [clauseReader,soundReader,clauseCode] using loop_code literalReader literalCode value literal_code c tail []

private theorem clause_sound (w : Word) (c : CNF.Clause ℕ) (tail : Word)
    (ok : clauseReader.run w=some (c,tail)) : ∃ ls, w=clauseCode ls++tail ∧ ls.map value=c := by
  obtain ⟨ls,raw,m⟩ := loop_sound literalReader literalCode value literal_sound w [] c tail ok
  exact ⟨ls,raw,by simpa using m⟩

/-- Read the entire file and reject any bits after the final formula terminator. -/
def read (w : Word) : Option (CNF ℕ) :=
  match loop clauseReader w [] with
  | some (f,[]) => some f
  | _ => none

theorem read_code (F : BinarySATRaw.Formula) : read (code F)=some (meaning F) := by
  have ok := loop_code clauseReader clauseCode (List.map value) clause_code F [] []
  simp only [List.append_nil,List.reverse_nil,List.nil_append] at ok
  simp only [read,code,ok,meaning]

theorem read_iff (w : Word) (F : CNF ℕ) :
    read w=some F ↔ ∃ raw, w=code raw ∧ meaning raw=F := by
  constructor
  · intro ok
    cases h : loop clauseReader w [] with
    | none => simp [read,h] at ok
    | some p =>
      obtain ⟨f,left⟩ := p
      cases left with
      | cons b rest => simp [read,h] at ok
      | nil =>
        obtain rfl := Option.some.inj (show some f=some F by simpa [read,h] using ok)
        obtain ⟨raw,wire,mapped⟩ := loop_sound clauseReader clauseCode (List.map value) clause_sound w [] f [] h
        exact ⟨raw,by simpa [code] using wire,by simpa [meaning] using mapped⟩
  · rintro ⟨raw,rfl,rfl⟩
    exact read_code raw

theorem read_eq_parse (w : Word) : read w=HistoryCNF.parse w := by
  cases h : read w with
  | some f => exact ((BinarySATRaw.parse_iff w f).mpr ((read_iff w f).mp h)).symm
  | none =>
    cases p : HistoryCNF.parse w with
    | none => rfl
    | some f =>
      have unexpected := (read_iff w f).mpr ((BinarySATRaw.parse_iff w f).mp p)
      rw [h] at unexpected
      contradiction

theorem read_serialize (F : CNF (Fin n)) :
    read (HistoryCNF.serialize F)=some (F.relabel Fin.val) := by
  rw [read_eq_parse,HistoryCNF.parse_serialize]

end PhysicalPnp.WiringStreamParse
