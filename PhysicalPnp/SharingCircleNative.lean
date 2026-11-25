import PhysicalPnp.SharingCircleSeam
import PhysicalPnp.BinarySATRaw
import PhysicalPnp.FiniteObservation
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Bitwise

/-! A fixed finite scanner evaluates the circle's periodic valuation
directly on the least-significant-first numerical names of the raw CNF.
The registers are independent of the number of cells or numeral bits. -/

namespace PhysicalPnp.SharingCircle.Reader

open Std.Sat
open BinarySATRaw (code clauseCode digitsCode value meaning)
open private frame from PhysicalPnp.HistoryCNF

def residue (i : Fin 12) : Bool := decide (i.val=0 ∨ i.val=1 ∨ i.val=6 ∨ i.val=10)
def valuation (n : ℕ) : Bool := residue (n : Fin 12)

theorem numbered (v : Site n) : valuation (finProdFinEquiv v).val=lift periodic v := by
  obtain ⟨i,t⟩:=v
  have rem (j : ℕ) : valuation j=decide (j%12=0 ∨ j%12=1 ∨ j%12=6 ∨ j%12=10) := rfl
  change valuation (t.val+4*i.val)=lift periodic (i,t)
  rw [rem]
  fin_cases t <;> apply Bool.eq_iff_iff.mpr <;> simp [lift,periodic] <;> omega

inductive State
  | top (valid : Bool)
  | row (valid hit : Bool)
  | sign (valid hit : Bool)
  | tag (valid hit polarity : Bool) (index shift : Fin 12)
  | digit (valid hit polarity : Bool) (index shift : Fin 12)
  | done (answer : Bool)
  deriving Fintype

def step : State→Bool→State
  | .top ok,true=>.row ok false
  | .top ok,false=>.done ok
  | .row ok hit,true=>.sign ok hit
  | .row ok hit,false=>.top (ok && hit)
  | .sign ok hit,b=>.tag ok hit b 0 1
  | .tag ok hit b a z,true=>.digit ok hit b a z
  | .tag ok hit b a _,false=>.row ok (hit || (residue a == b))
  | .digit ok hit b a z,d=>.tag ok hit b (a+if d then z else 0) (z+z)
  | .done _,_=>.done false

def finish : State→Bool | .done a=>a | _=>false
def read (x : Word) := finish (x.foldl step (.top true))

private theorem digits (ds : Word) (ok hit b : Bool) (a z : Fin 12) :
    (digitsCode ds).foldl step (.tag ok hit b a z)=.row ok (hit || (residue (a+z*(ds.foldr Nat.bit 0 : ℕ))==b)) := by
  induction ds generalizing a z with
  | nil=>simp [digitsCode,frame,step]
  | cons d ds ih=>
    change (digitsCode ds).foldl step (.tag ok hit b (a+if d then z else 0) (z+z))=_
    rw [ih,List.foldr_cons]
    congr 3
    apply congrArg residue
    cases d <;> simp [Nat.bit_false,Nat.bit_true] <;> ring

private theorem clause (c : List BinarySATRaw.Literal) (ok hit : Bool) :
    (clauseCode c).foldl step (.row ok hit)=.top (ok && (hit || c.any (fun l=>valuation (value l).1 == l.2))) := by
  induction c generalizing hit with
  | nil=>simp [clauseCode,frame,step]
  | cons l c ih=>
    change (digitsCode l.1 ++ clauseCode c).foldl step (.tag ok hit l.2 0 1)=_
    rw [List.foldl_append,digits,ih]
    simp [valuation,value,Bool.or_assoc]

private theorem serialized (F : BinarySATRaw.Formula) (ok : Bool) :
    (code F).foldl step (.top ok)=.done (ok && (meaning F).eval valuation) := by
  induction F generalizing ok with
  | nil=>simp [code,frame,step,meaning,CNF.eval]
  | cons c F ih=>
    change (clauseCode c ++ code F).foldl step (.row ok false)=_
    rw [List.foldl_append,clause,ih]
    simp [meaning,CNF.eval,CNF.Clause.eval,Bool.and_assoc,Function.comp_def,value]

theorem parsed (x : Word) (F : CNF ℕ) (ok : HistoryCNF.parse x=some F) : read x=F.eval valuation := by
  obtain ⟨R,rfl,rfl⟩:=(BinarySATRaw.parse_iff ..).mp ok
  simp [read,serialized,finish]

theorem checked (e σ : Order n) : read (word e σ)=(formula e σ).eval (lift periodic) := by
  rw [word,parsed _ _ (HistoryCNF.parse_serialize _),coded,CNF.eval_relabel,CNF.eval_relabel]
  exact congrArg (fun a=>(formula e σ).eval a) (funext numbered)

theorem sound_on_wiring (e σ : Order n) (ok : read (word e σ)=true) : HistoryCNF.BinarySAT (word e σ) := by
  rw [checked] at ok
  exact (word_iff ..).mpr ⟨_,reduced_of_checks _ ((eval_iff ..).mp ok)⟩

theorem circle (n : ℕ) : read (word (rot n) (straight n))=decide (3∣n) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · exact fun h=>(circle_iff n).mp (sound_on_wiring _ _ h)
  · intro d; rw [checked,eval_iff]
    exact checks_lift _ (periodic_model _ d)

theorem matched_read (r : ℕ) (yes : Bool) : read (matched r yes)=yes := by
  cases yes with
  | true=>simp [matched,circle]
  | false=>
    apply Bool.eq_false_iff.mpr
    exact fun h=>Bool.noConfusion ((matched_iff r false).mp (sound_on_wiring _ _ h))

theorem native : ∃ M : Machine,∀x : Word,
    (M.run (M.initial x []) (x.length+1)).control=.halt (read x) :=
  FiniteObservation.linear_scanner (State.top true) step finish

end PhysicalPnp.SharingCircle.Reader
