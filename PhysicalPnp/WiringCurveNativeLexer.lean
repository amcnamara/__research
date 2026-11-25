import Mathlib.Data.Fintype.Sum
import PhysicalPnp.WiringCurveNativeAdd
import PhysicalPnp.FixedSearchLastScanner

/-! A finite token controller can consume a literal bit or a canonical
framed numeral. Each numeral supplies all 32 absolute tests and all 32
bounded additions to the saved numeral. Three copyable raw cursors
implement this on the ordinary single-head tape. -/
namespace PhysicalPnp.WiringCurve.Native.Lexer

open BinarySATWindows (window)
open BinarySATCursors (Streams)

abbrev Key := Bool × Offset
abbrev Matches := Key→Bool
inductive Cmd (Q : Type)
  | finish (accept : Bool)
  | bit (next : Bool→Q)
  | name (save : Bool) (next : Matches→Q)
structure Parser (Q : Type) where
  start : Q
  command : Q→Cmd Q

abbrev Track := Offset × Bool
abbrev Bank := Key→Track

def key (i : Fin 64) : Key := (decide (32≤i.val),⟨i.val%32,by omega⟩)
def slot (k : Key) : Fin 64 := ⟨if k.1 then 32+k.2.val else k.2.val,by split <;> omega⟩
@[simp] theorem key_slot (k : Key) : key (slot k)=k := by
  rcases k with ⟨b,v⟩
  have hv:=v.isLt
  cases b
  · apply Prod.ext
    · change decide (32≤v.val)=false; simp [Nat.not_le.mpr hv]
    · apply Fin.ext;change v.val%32=v.val;omega
  · apply Prod.ext
    · change decide (32≤32+v.val)=true;simp
    · apply Fin.ext;change (32+v.val)%32=v.val;omega

private def tabulate {α : Type} {n : ℕ} (f : Fin n→α) : Fin n→α :=
  let table:=Vector.ofFn f
  table.get
private theorem tabulate_eq {α : Type} {n : ℕ} (f : Fin n→α) (i : Fin n) : tabulate f i=f i := by
  simp [tabulate,Vector.get]

private def cache (f : Bank) : Bank :=
  let table:=tabulate (fun i=>f (key i))
  fun k=>table (slot k)
private theorem cache_eq (f : Bank) (k : Key) : cache f k=f k := by
  change tabulate _ (slot k)=f k
  rw [tabulate_eq,key_slot]

def get (s : Bank) (k : Key) := s k
def seed : Bank := cache (fun k=>(k.2,true))
def tick (s : Bank) (base out : Bool) : Bank := cache fun k=>
  let t:=s k;let ref:=k.1 && base
  (half t.1 ref,t.2 && low t.1 ref out)

def result (s : Bank) (remaining : Bool) : Matches := fun k=>
  let t:=get s k;t.2 && decide (t.1.val=0) && !(k.1 && remaining)

@[simp] theorem get_seed (k : Key) : get seed k=(k.2,true) := by rw [get,seed,cache_eq]
@[simp] theorem get_tick (s : Bank) (k : Key) (b d : Bool) :
    get (tick s b d) k=(half (get s k).1 (k.1 && b),(get s k).2 && low (get s k).1 (k.1 && b) d) := by
  rw [get,tick,cache_eq];rfl

inductive Reg | main | saved | cmp deriving Fintype, DecidableEq
inductive State (Q : Type) | main (q : Q) (stored : Bool) | digits (q : Q) (stored last : Bool) (table : Bank)

instance [Fintype Q] : Fintype (State Q) := Fintype.ofEquiv ((Q×Bool) ⊕ (Q×Bool×Bool×Bank)) {
  toFun:=fun | .inl (q,b)=>.main q b | .inr (q,b,l,s)=>.digits q b l s
  invFun:=fun | .main q b=>.inl (q,b) | .digits q b l s=>.inr (q,b,l,s)
  left_inv:=by rintro (⟨_,_⟩|⟨_,_,_,_⟩) <;> rfl
  right_inv:=by rintro (_|_) <;> rfl }

inductive Edit | one | begin (save : Bool) | digits (more : Bool)

def change : Edit→BinarySATWindows.Change Reg
  | .one,.main=>(.main,.one)
  | .begin _,.cmp=>(.saved,.stay)
  | .begin true,.saved=>(.main,.stay)
  | .digits _,.main=>(.main,.two)
  | .digits adv,.cmp=>(.cmp,if adv then .two else .stay)
  | _,i=>(i,.stay)

def part : Mark×Mark→Option Bool | (.bit true,.bit d)=>some d | _=>none

def action (P : Parser Q) : State Q→(Reg→Mark×Mark)→Bool ⊕ State Q × Edit
  | .main q stored,h=>match P.command q with
    | .finish b=>.inl (b && decide ((h .main).1=.delimiter))
    | .bit f=>match (h .main).1 with | .bit d=>.inr (.main (f d) stored,.one) | _=>.inl false
    | .name save _=>.inr (.digits q stored true seed,.begin save)
  | .digits q stored last s,h=>match P.command q with
    | .name save f=>
      let cmp:=if stored then part (h .cmp) else none
      match h .main with
      | (.bit true,.bit d)=>.inr (.digits q stored d (tick s (cmp.getD false) d),.digits cmp.isSome)
      | (.bit false,_)=>if last then .inr (.main (f (result s cmp.isSome)) (save || stored),.one) else .inl false
      | _=>.inl false
    | _=>.inl false

def program (P : Parser Q) : BinarySATWindows.Program Reg (State Q) where
  start:=.main P.start false
  act q h:=match action P q h with | .inl b=>.stop b | .inr (t,e)=>.next t (change e)

structure Snap where
  main : List Mark
  saved : List Mark
  cmp : List Mark

def view (s : Snap) : Streams Reg | .main=>s.main | .saved=>s.saved | .cmp=>s.cmp

def edit (s : Snap) : Edit→Snap
  | .one=>{s with main:=s.main.tail}
  | .begin save=>⟨s.main,if save then s.main else s.saved,s.saved⟩
  | .digits more=>⟨s.main.tail.tail,s.saved,if more then s.cmp.tail.tail else s.cmp⟩

theorem edit_eq (s : Snap) (e : Edit) : BinarySATWindows.update (change e) (view s)=view (edit s e) := by
  funext r;cases e <;> cases r <;> first | rfl | (rename_i b;cases b <;> rfl)

abbrev Halts (P : Parser Q) (q : State Q) (s : Snap) (ans : Bool) :=
  ∃t,BinarySATWindows.Runs (program P) q (view s) t ans

theorem stop {P : Parser Q} {q s ans} (h : action P q (window ∘ view s)=.inl ans) : Halts P q s ans :=
  ⟨1,.halt (by simp [program,h])⟩

theorem takeStep {P : Parser Q} {q q' s e ans} (h : action P q (window ∘ view s)=.inr (q',e))
    (tail : Halts P q' (edit s e) ans) : Halts P q s ans := by
  obtain ⟨t,run⟩:=tail;exact ⟨t+1,.next (q':=q') (f:=change e) (by simp [program,h]) (edit_eq s e ▸ run)⟩

private def rank (s : State Q) : ℕ := match s with | .main ..=>1 | .digits ..=>0
private def fuel (q : State Q) (s : Streams Reg) := 2*(s .main).length+rank q

private theorem decreases {P : Parser Q} {s : Streams Reg} {q q' e}
    (h : action P q (window ∘ s)=.inr (q',e)) : fuel q' (BinarySATWindows.update (change e) s)<fuel q s := by
  cases q with
  | main q st=>
    cases cmd:P.command q with
    | finish=>simp [action,cmd] at h
    | bit f=>
      have non:(s .main).length≠0:=by intro z;have empty:=List.length_eq_zero_iff.mp z;simp [action,cmd,Function.comp_apply,empty,window] at h
      simp only [action,cmd,Function.comp_apply] at h
      split at h
      · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Sum.inr.inj h)
        simp [fuel,rank,change,BinarySATWindows.update,BinarySATWindows.shift,List.length_tail];omega
      · simp at h
    | name save f=>simp only [action,cmd,Sum.inr.injEq,Prod.mk.injEq] at h
                   obtain ⟨rfl,rfl⟩:=h;cases save <;> simp [fuel,rank,change,BinarySATWindows.update,BinarySATWindows.shift]
  | digits q st last table=>
    cases cmd:P.command q with
    | finish=>simp [action,cmd] at h
    | bit=>simp [action,cmd] at h
    | name save f=>
      have non:(s .main).length≠0:=by intro z;have empty:=List.length_eq_zero_iff.mp z;simp [action,cmd,Function.comp_apply,empty,window] at h
      simp only [action,cmd,Function.comp_apply] at h
      split at h
      · simp only [Sum.inr.injEq,Prod.mk.injEq] at h;obtain ⟨rfl,rfl⟩:=h
        simp [fuel,rank,change,BinarySATWindows.update,BinarySATWindows.shift,List.length_tail];omega
      · split at h
        · obtain ⟨rfl,rfl⟩:=Prod.mk.inj (Sum.inr.inj h)
          simp [fuel,rank,change,BinarySATWindows.update,BinarySATWindows.shift,List.length_tail];omega
        · simp at h
      · simp at h

theorem instruction_bound {P : Parser Q} {q s t b} (h : BinarySATWindows.Runs (program P) q s t b) : t≤fuel q s+1 := by
  induction h with
  | halt=>omega
  | @next q s q0 f t b act _ ih=>
    cases h:action P q (window ∘ s) with
    | inl v=>simp [program,h] at act
    | inr v=>rcases v with ⟨q,e⟩;simp only [program,h,BinarySATWindows.Action.next.injEq] at act
             obtain ⟨rfl,rfl⟩:=act;have d:=decreases h;omega

noncomputable def machine [Fintype Q] (P : Parser Q) := BinarySATWindows.machine (program P)
noncomputable def clock : Polynomial ℕ := 8*(Polynomial.X+2)^2

theorem native [Fintype Q] (P : Parser Q) (x : Word) (ans : Bool)
    (h : Halts P (.main P.start false) ⟨BinarySATCursors.raw x [],BinarySATCursors.raw x [],BinarySATCursors.raw x []⟩ ans) :
    ((machine P).run ((machine P).initial x []) (clock.eval x.length)).control=.halt ans := by
  obtain ⟨t,run⟩:=h
  have init : view ⟨BinarySATCursors.raw x [],BinarySATCursors.raw x [],BinarySATCursors.raw x []⟩=
      fun _ : Reg=>BinarySATCursors.raw x []:=by funext r;cases r <;> rfl
  rw [init] at run
  have small:=instruction_bound run
  simp [fuel,rank,BinarySATCursors.raw] at small
  apply (machine P).halt_persists _ _ (BinarySATWindows.runs _ x [] run)
  simp only [clock,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,List.length_nil,Nat.add_zero]
  calc
    _≤2*(2*(2*(x.length+2)))*(x.length+2):=by gcongr;omega
    _=8*(x.length+2)^2:=by ring

end PhysicalPnp.WiringCurve.Native.Lexer
