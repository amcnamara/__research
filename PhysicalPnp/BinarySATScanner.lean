import PhysicalPnp.HistoryCNF
import Mathlib.Tactic.DeriveFintype

/-! A synchronized input and certificate scanner for the existing binary
SAT encoding. Certificate bits mark literal signs in the source string. -/
namespace PhysicalPnp.BinarySATGrammar

inductive State where
  | top | clause (hit : Bool) | sign (hit : Bool) | tag (hit : Bool) | digit (hit : Bool) | done | bad
  deriving DecidableEq, Fintype

def step : State→Bool→Bool→State
  | .sign h => fun _ f => .tag (h || f)
  | .top => fun a f => if f then .bad else if a then .clause false else .done
  | .clause h => fun a f => if f then .bad else if a then .sign h else if h then .top else .bad
  | .tag h => fun a f => if f then .bad else if a then .digit h else .clause h
  | .digit h => fun _ f => if f then .bad else .tag h
  | .done | .bad => fun _ _ => .bad

def valid (x w : Word) := decide ((x.zip w).foldl (fun q p => step q p.1 p.2) .top = .done)

def digits : Word→Word
  | true::b::rest => b::digits rest
  | _ => []

def address (x : Word) := (digits x).foldr Nat.bit 0

def selected : Word→Word→List (ℕ × Bool)
  | a::xs,f::fs => (if f then [(address xs,a)] else []) ++ selected xs fs
  | _,_ => []

def Consistent (l : List (ℕ × Bool)) := ∀ a∈l,∀ b∈l,a.1=b.1 → a.2=b.2

abbrev Tape := List (Bool × Bool)
abbrev Marked := (Word × Bool) × Bool
abbrev MarkedFormula := List (List Marked)

def frameTape (emit : α→Tape) : List α→Tape
  | [] => [(false,false)]
  | x::xs => (true,false)::(emit x++frameTape emit xs)

def digitTape (ds : Word) := frameTape (fun b => [(b,false)]) ds
def litTape (l : Marked) := (l.1.2,l.2)::digitTape l.1.1
def clauseTape (c : List Marked) := frameTape litTape c
def formTape (F : MarkedFormula) := frameTape clauseTape F
def Covered (F : MarkedFormula) := ∀c∈F,c.any Prod.snd=true
def run (q : State) (t : Tape) := t.foldl (fun s p => step s p.1 p.2) q

private def Top (t : Tape) := ∃F,t=formTape F ∧ Covered F
private def Clause (h : Bool) (t : Tape) :=
  ∃ c t',t=clauseTape c++t' ∧ (h || c.any Prod.snd)=true ∧ Top t'
private def Tags (h : Bool) (t : Tape) := ∃ ds t',t=digitTape ds++t' ∧ Clause h t'
private def Suffices : State→Tape→Prop
  | .top,t => Top t
  | .clause h,t => Clause h t
  | .sign h,t => ∃ a f t',t=(a,f)::t' ∧ Tags (h || f) t'
  | .tag h,t => Tags h t
  | .digit h,t => ∃a t',t=(a,false)::t' ∧ Tags h t'
  | .done,t => t=[]
  | .bad,_ => False

private theorem prepend (q : State) (a f : Bool) (t : Tape) (ok : Suffices (step q a f) t) :
    Suffices q ((a,f)::t) := by
  cases q with
  | top =>
    cases f with
    | true => exact ok.elim
    | false =>
      cases a with
      | false => exact ⟨[],by rw [show t=[] from ok]; rfl,by simp [Covered]⟩
      | true =>
        obtain ⟨c,t',rfl,hit,F,rfl,rest⟩ := ok
        refine ⟨c::F,rfl,?_⟩
        intro cl member
        rcases List.mem_cons.mp member with rfl|other
        · exact hit
        · exact rest _ other
  | clause h =>
    cases f with
    | true => exact ok.elim
    | false =>
      cases a with
      | false =>
        cases h
        · exact ok.elim
        · exact ⟨[],t,rfl,rfl,ok⟩
      | true =>
        obtain ⟨s,m,_,rfl,ds,_,rfl,c,t',rfl,hit,rest⟩ := ok
        refine ⟨((ds,s),m)::c,t',?_,?_,rest⟩
        · simp [clauseTape,frameTape,litTape,List.append_assoc]
        · simpa only [List.any_cons,Bool.or_assoc] using hit
  | sign h => exact ⟨a,f,t,rfl,ok⟩
  | tag h =>
    cases f with
    | true => exact ok.elim
    | false =>
      cases a with
      | false => exact ⟨[],t,rfl,ok⟩
      | true =>
        obtain ⟨b,_,rfl,ds,t',rfl,rest⟩ := ok
        exact ⟨b::ds,t',rfl,rest⟩
  | digit h =>
    cases f
    · exact ⟨a,t,rfl,ok⟩
    · exact ok.elim
  | done => cases f <;> exact ok.elim
  | bad => cases f <;> exact ok.elim

private theorem accepted (t : Tape) (q : State) (h : run q t=.done) : Suffices q t := by
  induction t generalizing q with
  | nil => change q=.done at h; subst q; rfl
  | cons head t ih => exact prepend q head.1 head.2 t (ih _ h)

private theorem digit_steps (ds : Word) (t : Tape) (h : Bool) :
    run (.tag h) (digitTape ds++t)=run (.clause h) t := by
  induction ds with
  | nil => rfl
  | cons b ds ih => exact ih

private theorem clause_steps (c : List Marked) (t : Tape) (h : Bool) :
    run (.clause h) (clauseTape c++t)=if h || c.any Prod.snd then run .top t else run .bad t := by
  induction c generalizing h with
  | nil => cases h <;> rfl
  | cons l c ih =>
    change run (.tag (h || l.2)) ((digitTape l.1.1++clauseTape c)++t)=_
    rw [List.append_assoc,digit_steps,ih]
    simp only [List.any_cons]
    exact congrArg (fun flag : Bool => if flag then run .top t else run .bad t) (Bool.or_assoc h l.2 (c.any Prod.snd))

private theorem form_steps (F : MarkedFormula) (good : Covered F) : run .top (formTape F)=.done := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
    change run (.clause false) (clauseTape c++formTape cs)=.done
    rw [clause_steps,good c List.mem_cons_self]
    exact ih (fun cl h => good cl (List.mem_cons_of_mem _ h))

theorem run_iff (t : Tape) : run .top t=.done ↔ ∃ F : MarkedFormula,t=formTape F ∧ Covered F :=
  ⟨accepted t .top,fun ⟨F,h,cov⟩ => h ▸ form_steps F cov⟩

end PhysicalPnp.BinarySATGrammar
