import PhysicalPnp.WiringCurvePhases
import PhysicalPnp.WiringCurveFive
import PhysicalPnp.SharingCircleNative

/-! A single streaming finite register tests each phase on the numerical
literal addresses of the raw file and counts clause headers modulo 24.
Three copies in a product machine return any chosen bit of the resulting
field element after one forward scan. -/
namespace PhysicalPnp.WiringCurve.Scan

open Std.Sat SharingCircle
open BinarySATRaw (code clauseCode digitsCode value meaning)
open private frame from PhysicalPnp.HistoryCNF

/-- Valuation of a canonical copy extension, on raw names modulo 12. -/
def residue (p : Fin 3) (a : Fin 12) : Bool :=
  if a.val%4<2 then decide (a.val/4=p.val)
  else if a.val%4=2 then decide (a.val/4≠p.val) else false

def valuation (p : Fin 3) (i : ℕ) := residue p i

theorem numbered (p : Fin 3) (v : Site n) : valuation p (finProdFinEquiv v).val=lift (phase p) v := by
  obtain ⟨i,t⟩:=v
  change valuation p (t.val+4*i.val)=lift (phase p) (i,t)
  have spelling (j : ℕ) : valuation p j =
      (if (j%12)%4<2 then decide ((j%12)/4=p.val) else if (j%12)%4=2 then decide ((j%12)/4≠p.val) else false) := rfl
  rw [spelling]
  fin_cases t <;> apply Bool.eq_iff_iff.mpr <;> simp [lift,phase] <;> omega

set_option synthInstance.maxSize 2048 in
inductive State
  | top (count : Fin 24) (valid : Bool)
  | row (count : Fin 24) (valid hit : Bool)
  | sign (count : Fin 24) (valid hit : Bool)
  | tag (count : Fin 24) (valid hit polarity : Bool) (address shift : Fin 12)
  | digit (count : Fin 24) (valid hit polarity : Bool) (address shift : Fin 12)
  | done (count : Fin 24) (answer : Bool)
  deriving Fintype

def step (p : Fin 3) : State→Bool→State
  | .top q ok,true=>.row (q+1) ok false
  | .top q ok,false=>.done q ok
  | .row q ok hit,true=>.sign q ok hit
  | .row q ok hit,false=>.top q (ok && hit)
  | .sign q ok hit,b=>.tag q ok hit b 0 1
  | .tag q ok hit b a z,true=>.digit q ok hit b a z
  | .tag q ok hit b a _,false=>.row q ok (hit || (residue p a == b))
  | .digit q ok hit b a z,d=>.tag q ok hit b (a+if d then z else 0) (z+z)
  | .done _ _,_=>.done 0 false

private theorem digits (p : Fin 3) (q : Fin 24) (ds : Word) (ok hit b : Bool) (a z : Fin 12) :
    (digitsCode ds).foldl (step p) (.tag q ok hit b a z)=
    .row q ok (hit || (residue p (a+z*(ds.foldr Nat.bit 0 : ℕ))==b)) := by
  induction ds generalizing a z with
  | nil=>simp [digitsCode,frame,step]
  | cons d ds ih=>
    change (digitsCode ds).foldl (step p) (.tag q ok hit b (a+if d then z else 0) (z+z))=_
    rw [ih,List.foldr_cons]
    congr 3
    apply congrArg (residue p)
    cases d <;> simp [Nat.bit_false,Nat.bit_true] <;> ring

private theorem clause (p : Fin 3) (q : Fin 24) (c : List BinarySATRaw.Literal) (ok hit : Bool) :
    (clauseCode c).foldl (step p) (.row q ok hit)=
      .top q (ok && (hit || c.any (fun l=>valuation p (value l).1 == l.2))) := by
  induction c generalizing hit with
  | nil=>simp [clauseCode,frame,step]
  | cons l c ih=>
    change (digitsCode l.1 ++ clauseCode c).foldl (step p) (.tag q ok hit l.2 0 1)=_
    rw [List.foldl_append,digits,ih]
    simp [valuation,value,Bool.or_assoc]

private theorem serialized (p : Fin 3) (F : BinarySATRaw.Formula) (q : Fin 24) (ok : Bool) :
    (code F).foldl (step p) (.top q ok)=.done (q+F.length) (ok && (meaning F).eval (valuation p)) := by
  induction F generalizing q ok with
  | nil=>simp [code,frame,step,meaning,CNF.eval]
  | cons c F ih=>
    change (clauseCode c ++ code F).foldl (step p) (.row (q+1) ok false)=_
    rw [List.foldl_append,clause,ih]
    simp [meaning,CNF.eval,CNF.Clause.eval,Bool.and_assoc,Function.comp_def,value,add_assoc,add_comm,add_left_comm]

abbrev Bank := Fin 3→State
def initial : Bank := fun _=>.top 0 true
def tick (s : Bank) (b : Bool) : Bank := fun p=>step p (s p) b

def fieldWeight (q : Fin 24) : Five.Scalar := if q.val<12 then 1 else 4

def vote : State→Bool | .done _ a=>a | _=>false

def finish (s : Bank) : Five.Scalar := match s 0 with
  | .done q _=>fieldWeight q * ((Finset.univ.filter (fun p=>vote (s p))).card : ℕ)
  | _=>0

def coefficient (x : Word) := finish (x.foldl tick initial)

private theorem coord (x : Word) (s : Bank) (p : Fin 3) : (x.foldl tick s) p=x.foldl (step p) (s p) := by
  induction x generalizing s with
  | nil=>rfl
  | cons b x ih=>exact ih (tick s b)

theorem parsed (x : Word) (F : CNF ℕ) (ok : HistoryCNF.parse x=some F) :
    coefficient x=fieldWeight F.length *((Finset.univ.filter (fun p : Fin 3=>F.eval (valuation p))).card : ℕ) := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff ..).mp ok
  have bank : (code R).foldl tick initial=fun p=>State.done R.length ((meaning R).eval (valuation p)):=by
    funext p; rw [coord];simp [initial,serialized]
  simp [coefficient,bank,finish,vote,meaning]

/-- A fixed machine for any requested Boolean readout of the field element. -/
theorem native (observe : Five.Scalar→Bool) : ∃M : Machine,∀x : Word,
    (M.run (M.initial x []) (x.length+1)).control=.halt (observe (coefficient x)) :=
  FiniteObservation.linear_scanner initial tick (observe ∘ finish)

end PhysicalPnp.WiringCurve.Scan
