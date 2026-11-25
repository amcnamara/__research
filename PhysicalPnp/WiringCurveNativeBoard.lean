import PhysicalPnp.WiringCurveNativeTemplate
import PhysicalPnp.WiringCurveDiscovery
import Mathlib.Data.List.OfFn

/-! The exact byte language of the three-station rearrangement family, with
all signs, all repeated ports and both wraparound connections validated. -/
namespace PhysicalPnp.WiringCurve.Native.Board

open Std.Sat SharingCircle Blocks Template BinarySATRaw
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF
open private turn0 turn1 turn2 from PhysicalPnp.WiringCurveBlocks

inductive Port | localSite (lane : Fin 3) (kind : Fin 4) | successor (lane : Fin 3) | outgoing (lane : Fin 3)
  deriving DecidableEq

def rows (l : Fin 3) : CNF Port :=
  (Triple.mk (.localSite l 0) (.successor l) (.outgoing l)).rows ++
  (Triple.mk (.localSite l 0) (.localSite l 2) (.localSite l 3)).rows ++
  (Triple.mk (.localSite l 1) (.localSite l 2) (.localSite l 3)).rows

private def rowTokens (c : CNF.Clause A) : List (Token A) :=
  c.flatMap (fun l=>[.bit true,.bit l.2,.name l.1])++[.bit false]
private def tokens (F : CNF A) : List (Token A) := F.flatMap (fun c=>.bit true::rowTokens c)
def blueprint : List (Token Port) := tokens ((List.finRange 3).flatMap rows)

private def addr (g : Bool×Order 3) : Port→Lexer.Key
  | .localSite l kind=>(true,⟨4*l.val+kind.val,by omega⟩)
  | .successor l=>if g.1 && (l==2) then (false,0) else (true,⟨4*(l.val+1),by omega⟩)
  | .outgoing l=>match (g.2 l).val with
    | 0=>(true,9)
    | 1=>if g.1 then (false,1) else (true,13)
    | _=>if g.1 then (false,5) else (true,17)

def format : Format Port (Order 3) := ⟨blueprint.drop 4,addr,12⟩

private def named (ps : Program r) (j : Fin (r+1)) : Port→Site (3*r+3)
  | .localSite l k=>(pos j l,k)
  | .successor l=>data (rot _ (pos j l))
  | .outgoing l=>copy (wires ps (pos j l))

private theorem separated (ps : Program r) (j : Fin (r+1)) (l : Fin 3) :
    (rows l).relabel (named ps j)=SharingCircle.block (rot _) (wires ps) (pos j l) := rfl

private theorem next_val (j : Fin (r+1)) : (rot _ j).val=if j.val+1=r+1 then 0 else j.val+1 := by
  obtain ⟨i,hi⟩:=j
  by_cases end_:i=r
  · subst i;rw [show rot _ (⟨r,hi⟩ : Fin (r+1))=0 from finRotate_last'];simp
  · rw [show rot _ (⟨i,hi⟩ : Fin (r+1))=⟨i+1,by omega⟩ from finRotate_of_lt (by omega)]
    simp [end_]

private theorem numeric (ps : Program r) (j : Fin (r+1)) (p : Port) :
    (finProdFinEquiv (named ps j p)).val =
    wanted (12*j.val) (addr (decide (j.val+1=r+1),ps j) p) := by
  have site (i : Fin (r+1)) (l : Fin 3) (t : Fin 4) :
      (finProdFinEquiv (pos i l,t)).val=t.val+4*(3*i.val+l.val):=rfl
  have three (l : Fin 3) : l=0 ∨ l=1 ∨ l=2 := by
    fin_cases l <;> decide
  cases p with
  | localSite l t=>simp only [named,addr,wanted,ite_true,site];omega
  | successor l=>
    rcases three l with rfl|rfl|rfl <;> simp only [named,data,turn0,turn1,turn2,site,addr,wanted,next_val]
    all_goals by_cases end_:j.val=r <;> simp [end_] <;> omega
  | outgoing l=>
    simp only [named,copy,wire_at,addr];generalize ps j l=t
    rcases three t with rfl|rfl|rfl <;> simp only [straight,Equiv.trans_apply,turn0,turn1,turn2,site,wanted,next_val]
    all_goals by_cases end_:j.val=r <;> simp [end_] <;> omega

private def render (val : A→ℕ) : List (Token A)→Word
  | []=>[]
  | .bit b::xs=>b::render val xs
  | .name l::xs=>digitsCode (val l).bits++render val xs

private theorem render_append (val : A→ℕ) (xs ys : List (Token A)) :
    render val (xs++ys)=render val xs++render val ys := by
  induction xs with
  | nil=>rfl
  | cons t ts ih=>cases t <;> simp [render,ih,List.append_assoc]

private theorem emit_render (a : ℕ) (p : Bool×Order 3) (xs : List (Token Port)) :
    emit format a p xs=render (fun l=>wanted a (addr p l)) xs := by
  induction xs with
  | nil=>rfl
  | cons t ts ih=>cases t <;> simp only [emit,render,ih];rfl

private def fragments (F : CNF ℕ) : Word := F.flatMap (fun c=>true::frame emitLiteral c)

private theorem render_row (val : A→ℕ) (c : CNF.Clause A) :
    render val (rowTokens c)=frame emitLiteral (c.relabel val) := by
  induction c with
  | nil=>rfl
  | cons l c ih=>
    change true::l.2::(digitsCode (val l.1).bits++render val (rowTokens c))=true::((l.2::digitsCode (val l.1).bits)++frame emitLiteral (CNF.Clause.relabel val c))
    rw [ih];rfl

private theorem render_formula (val : A→ℕ) (F : CNF A) :
    render val (tokens F)=fragments (CNF.relabel val F) := by
  induction F with
  | nil=>rfl
  | cons c F ih=>
    change true::render val (rowTokens c++tokens F)=true::(frame emitLiteral (c.relabel val)++fragments (CNF.relabel val F))
    rw [render_append,render_row,ih]

private theorem rendering (ps : Program r) (j : Fin (r+1)) :
    Template.block format (12*j.val) (decide (j.val+1=r+1),ps j)=
    fragments (CNF.relabel (fun l=>(finProdFinEquiv (named ps j l)).val) ((List.finRange 3).flatMap rows)) := by
  let p:Setting (Order 3):=(decide (j.val+1=r+1),ps j)
  change Template.block format (12*j.val) p=_
  rw [←render_formula];change _=render _ blueprint
  have names:(fun l=>(finProdFinEquiv (named ps j l)).val)=fun l=>wanted (12*j.val) (addr p l):=funext (numeric ps j)
  rw [names]
  have form:blueprint=.bit true::.bit true::.bit true::.name (.localSite 0 0)::format.body:=by decide +kernel
  rw [form];simp only [Template.block,Template.body,emit_render,render]
  congr 3

private theorem positions (r : ℕ) : List.finRange (3*r+3)=
    (List.finRange (r+1)).flatMap (fun j=>(List.finRange 3).map (pos j)) := by
  let cast (i : Fin (3*(r+1))) : Fin (3*r+3):=⟨i.val,by omega⟩
  have h:List.finRange (3*r+3)=List.ofFn cast:=by
    apply List.ext_getElem
    · simp only [List.length_finRange,List.length_ofFn];omega
    · intro i h₁ h₂;rw [List.getElem_finRange,List.getElem_ofFn];rfl
  rw [h,List.ofFn_mul']
  simp only [List.ofFn_eq_map,List.flatMap_def];rfl

private theorem fragment_formula (F : CNF ℕ) : emitFormula F=fragments F++[false] := by
  induction F with
  | nil=>rfl
  | cons c F ih=>change true::(frame emitLiteral c++emitFormula F)=true::((frame emitLiteral c++fragments F)++[false])
                 rw [ih,List.append_assoc]

private theorem source_groups (ps : Program r) :
    (coded (rot _) (wires ps)).relabel Fin.val=(List.finRange (r+1)).flatMap
       (fun j=>CNF.relabel (fun l=>(finProdFinEquiv (named ps j l)).val) ((List.finRange 3).flatMap rows)) := by
  let val:Site (3*r+3)→ℕ:=fun v=>(finProdFinEquiv v).val
  have one (j : Fin (r+1)) (l : Fin 3) : CNF.relabel val (SharingCircle.block (rot _) (wires ps) (pos j l))=
      CNF.relabel (fun p=>(finProdFinEquiv (named ps j p)).val) (rows l):=by
    rw [←separated];simp [CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def,val]
  have numbered:(coded (rot _) (wires ps)).relabel Fin.val=CNF.relabel val (formula (rot _) (wires ps)):=by
    simp [coded,CNF.relabel,CNF.Clause.relabel,List.map_map,Function.comp_def,val]
  have cmap {V U : Type} (a : V→ℕ) (l : List U) (g : U→CNF V) : CNF.relabel a (l.flatMap g) =
      l.flatMap (fun b=>CNF.relabel a (g b)) := by simp [CNF.relabel,List.map_flatMap]
  rw [numbered,formula,positions,List.flatMap_assoc]
  simp only [List.flatMap_map,Function.comp_def,cmap,one]

/-- The generic template writes exactly the repository's original CNF bytes,
including the global wraparound in the last group. -/
theorem file_stream (ps : Program r) : Blocks.file ps=stream format 0 (List.ofFn ps) := by
  rw [Blocks.file,word,HistoryCNF.serialize,fragment_formula,source_groups,stream_ofFn]
  simp only [Nat.zero_add,show format.stride.val=12 by rfl,rendering,fragments,List.flatMap_assoc]

/-- Membership, with all malformed or mismatching spellings rejected. -/
theorem recognized (xs : Word) : Lexer.scan (Template.parser format) xs=true ↔
    ∃(r : ℕ) (ps : Program r),xs=Blocks.file ps := by
  rw [Template.scan_iff,sequence_stream]
  constructor
  · rintro ⟨p,ps,rfl⟩
    let xs:=p::ps
    let prog : Program ps.length:=xs.get
    exact ⟨ps.length,prog,by rw [file_stream];change stream format 0 xs=stream format 0 (List.ofFn xs.get);rw [List.ofFn_get]⟩
  · rintro ⟨r,ps,rfl⟩
    exact ⟨ps 0,List.ofFn (fun i=>ps i.succ),by rw [file_stream,List.ofFn_succ]⟩

theorem native_runs (xs : Word) : let M:=Lexer.machine (Template.parser format)
    (M.run (M.initial xs []) (8*(xs.length+2)^2)).control=.halt (Lexer.scan (Template.parser format) xs) := by
  simpa [Lexer.clock] using Template.native format xs

theorem inP : InP (fun xs=>(Discovery.recognize xs).isSome) := by
  have agree : (fun xs=>(Discovery.recognize xs).isSome)=Lexer.scan (Template.parser format):=by
    funext x;apply Bool.eq_iff_iff.mpr;rw [recognized,Discovery.recognized]
  rw [agree];exact Lexer.inP _

end PhysicalPnp.WiringCurve.Native.Board
