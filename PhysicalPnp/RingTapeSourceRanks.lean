import PhysicalPnp.RingTapeSource

/-! A unary-rank interstage tape. Formula and clause delimiters, signs and row order
are the original parser's. Each name field consists of its dense rank many ones and
a zero. Ranks use the last-occurrence order of the existing packed source. -/
namespace PhysicalPnp.RingTapeSource

open BinarySATGrammar BinarySATRaw
open Std.Sat

inductive Event | control (b : Bool) | name (key : ℕ) (sign : Bool) | quiet
  deriving DecidableEq

def event : State → Bool → Word → Event
  | .top,b,_ | .clause _,b,_ => .control b
  | .sign _,b,s => .name (address s) b
  | _,_,_ => .quiet

def events (q : State) : Word → List Event
  | [] => []
  | b::s => event q b s :: events (advance q b) s

def Event.key : Event → Option ℕ | .name v _ => some v | _ => none

def visible : List Event → List Event := List.filter (· != .quiet)

/-- Recover an ordinary literal port's entire numeric label without inspecting its sign. -/
theorem address_digits (ds tail : Word) : address (digitsCode ds++tail)=ds.foldr Nat.bit 0 := by
  have e : digits (digitsCode ds++tail)=ds := by
    induction ds with
    | nil => rfl
    | cons b ds ih => exact congrArg (List.cons b) ih
  exact congrArg (List.foldr Nat.bit 0) e

def rowEvents (c : CNF.Clause ℕ) : List Event :=
  c.flatMap (fun l => [.control true,.name l.1 l.2]) ++ [.control false]

def formEvents (F : CNF ℕ) : List Event :=
  F.flatMap (fun c => .control true :: rowEvents c) ++ [.control false]

private theorem digits_events (ds s : Word) :
    visible (events (.tag true) (digitsCode ds++s))=visible (events (.clause true) s) := by
  induction ds with
  | nil => rfl
  | cons b ds ih => exact ih

private theorem row_events (c : List Literal) (s : Word) (h : Bool) :
    visible (events (.clause h) (clauseCode c++s))=
      rowEvents (c.map value) ++ visible (events (if h || !c.isEmpty then .top else .bad) s) := by
  induction c generalizing h with
  | nil => cases h <;> rfl
  | cons l ls ih =>
    change Event.control true :: Event.name (address ((digitsCode l.1 ++ clauseCode ls) ++ s)) l.2 ::
      visible (events (.tag (h || true)) ((digitsCode l.1 ++ clauseCode ls) ++ s))=_
    rw [List.append_assoc,address_digits,Bool.or_true,digits_events,ih]
    simp [rowEvents,value,List.append_assoc]

theorem emitted (F : Formula) (good : []∉F) :
    visible (events .top (code F))=formEvents (meaning F) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    have cc : c.isEmpty=false := by cases c <;> simp_all
    change Event.control true :: visible (events (.clause false) (clauseCode c++code cs))=_
    rw [row_events,cc]
    have tail:=ih (fun z=>good (List.mem_cons_of_mem _ z))
    rw [show (if false || !false then State.top else .bad)=.top by rfl,tail]
    simp [formEvents,meaning,List.append_assoc]

private theorem key_visible (es : List Event) : (visible es).filterMap Event.key=es.filterMap Event.key := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [visible,Event.key] at ih ⊢ <;> exact ih

private theorem keys_row (c : CNF.Clause ℕ) : (rowEvents c).filterMap Event.key=c.map Prod.fst := by
  induction c with
  | nil => rfl
  | cons l c ih => simpa [rowEvents,Event.key] using ih

private theorem form_cons (c : CNF.Clause ℕ) (F : CNF ℕ) :
    formEvents (c::F)=(Event.control true :: rowEvents c) ++ formEvents F := by
  simp [formEvents,List.append_assoc]

private theorem keys_form (F : CNF ℕ) :
    (formEvents F).filterMap Event.key=SpectralRawFormula.occurrences F := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    rw [form_cons,List.filterMap_append,ih]
    simp [Event.key,keys_row,SpectralRawFormula.occurrences]

def unary (j : ℕ) : Word := List.replicate j true ++ [false]

def render (F : CNF (Fin n)) : Word :=
  F.flatMap (fun c=>true::(c.flatMap (fun l=>true::l.2::unary l.1.val)++[false]))++[false]

def Event.emit (keys : List ℕ) : Event → Word
  | .quiet => []
  | .control b => [b]
  | .name v b => b :: unary (keys.idxOf v)

private theorem flat_visible (keys : List ℕ) (es : List Event) :
    (visible es).flatMap (Event.emit keys)=es.flatMap (Event.emit keys) := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [visible,Event.emit] at ih ⊢ <;> exact ih

open private row slot from PhysicalPnp.SpectralRawFormula

private theorem row_bytes (keys : List ℕ) (c : CNF.Clause ℕ) (found : ∀ l∈c,l.1∈keys) :
    (rowEvents c).flatMap (Event.emit keys)=
      (row keys c).flatMap (fun l=>true::l.2::unary l.1.val)++[false] := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    have ix:=List.idxOf_lt_length_iff.mpr (found l List.mem_cons_self)
    have later:=ih (fun y h=>found y (List.mem_cons_of_mem _ h))
    simp [rowEvents,Event.emit,row,slot,ix,List.append_assoc] at later ⊢
    exact later

private theorem form_bytes (keys : List ℕ) (F : CNF ℕ) (found : ∀c∈F, ∀l∈c,l.1∈keys) :
    (formEvents F).flatMap (Event.emit keys)=render (F.map (row keys)) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    rw [form_cons,List.flatMap_append,ih (fun y h=>found y (List.mem_cons_of_mem _ h))]
    simp [Event.emit,row_bytes _ c (found c List.mem_cons_self),render,List.append_assoc]

/-- The number of roles emitted before a given name can be tested entirely by
scanning *later occurrences*: count each final occurrence followed by a copy of v. -/
def rankCount (v : ℕ) : List ℕ → ℕ
  | [] => 0
  | a::as => (if a∉as ∧ v∈as then 1 else 0)+rankCount v as

theorem rankCount_eq (v : ℕ) (as : List ℕ) :
    rankCount v as=if v∈as then as.dedup.idxOf v else 0 := by
  induction as with
  | nil => simp [rankCount]
  | cons a as ih =>
    by_cases a∈as <;> by_cases v∈as <;> by_cases v=a <;>
      simp_all [rankCount,List.dedup_cons_of_mem,List.idxOf_cons,beq_iff_eq,eq_comm,
        Nat.add_comm]

def compact (x : Word) : Word :=
  let es:=events .top x
  es.flatMap (Event.emit (es.filterMap Event.key).dedup)

theorem compact_code (F : Formula) (good : []∉F) :
    compact (code F)=render (SpectralRawFormula.pack (meaning F)).formula := by
  have parsed:=emitted F good
  simp only [compact]
  rw [←key_visible,parsed,keys_form,←flat_visible,parsed]
  exact form_bytes (SpectralRawFormula.names _) _ (fun c hc l hl=>SpectralRawFormula.member _ c l hc hl)

def packedBytes (x : Word) := compact (normalize x)

theorem packedBytes_eq (x : Word) : packedBytes x=render (WiringSATTriples.source x).formula := by
  obtain ⟨F,h,good⟩ := (wellformed_code _).mp (normalized x)
  rw [←source_normalize x,packedBytes,h,compact_code F good]
  have clean : []∉(SpectralRawFormula.pack (meaning F)).formula := by
    intro bad
    have eq:=SpectralRawFormula.clause_shape (meaning F)
    have hh : 0∈List.map List.length (meaning F) := eq ▸ List.mem_map.mpr ⟨[],bad,rfl⟩
    exact (noEmpty F good) hh
  have hs : WiringSATTriples.source (code F)=SpectralRawFormula.pack (meaning F) := by
    unfold WiringSATTriples.source SpectralRawFormula.parse
    rw [BinarySATRaw.parse_code]
    change WiringSATTriples.clean _=_
    exact if_neg clean
  rw [hs]
where
  noEmpty (F : Formula) (h : []∉F) : 0∉List.map List.length (meaning F) := by
    simpa [List.mem_map,meaning] using h

end PhysicalPnp.RingTapeSource
