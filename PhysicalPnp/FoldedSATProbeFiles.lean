import PhysicalPnp.FoldedSAT
import PhysicalPnp.SerializedCNFSize
import PhysicalPnp.FiniteObservation
import PhysicalPnp.IncidenceBagColorSATMenuIndex

/-! Matched files for testing a folded field. The first row names the last
numeric coordinate, then every coordinate appears once in increasing order.
Thus the final row repeats the first name and the dense parser, which keeps
last occurrences, preserves the public coordinate numbering exactly. -/
namespace PhysicalPnp.FoldedSAT.ProbeFiles

open Std.Sat
open RobustWitness (Formula load)
abbrev Signs (k : ℕ) := Fin k→Bool

def terminal (s : Signs (n+1)) (yes : Bool) := if yes then s (Fin.last n) else !(s (Fin.last n))
private def units (s : Signs k) : Formula k := (List.finRange k).map (fun i=>[(i,s i)])
def formula (s : Signs (n+1)) (yes : Bool) : Formula (n+1) :=
  [(Fin.last n,s (Fin.last n))] :: units (Function.update s (Fin.last n) (terminal s yes))
def word (s : Signs (n+1)) (yes : Bool) := HistoryCNF.serialize (formula s yes)

private theorem units_eval (a s : Signs k) : (units s).eval a=true ↔ a=s := by
  change (units s).all (CNF.Clause.eval a)=true ↔ _
  simp [units,CNF.Clause.eval,funext_iff]

theorem eval_iff (s : Signs (n+1)) (yes : Bool) (a : Signs (n+1)) :
    (formula s yes).eval a=true ↔ a=s ∧ yes=true := by
  simp only [formula,CNF.eval_cons,Bool.and_eq_true,units_eval]
  have first_ : CNF.Clause.eval a [(Fin.last n,s (Fin.last n))]=true ↔ a (Fin.last n)=s (Fin.last n) := by simp [CNF.Clause.eval]
  rw [first_]
  cases yes with
  | true=>
    simp only [terminal,if_true,Function.update_eq_self,and_true]
    exact ⟨And.right,fun h=>⟨congrFun h _,h⟩⟩
  | false=>
    simp only [Bool.false_eq_true,and_false,iff_false]
    rintro ⟨first_,rfl⟩
    simp only [Function.update_self,terminal,Bool.false_eq_true,if_false] at first_
    cases h:s (Fin.last n) <;> simp [h] at first_

theorem decision (s : Signs (n+1)) (yes : Bool) : HistoryCNF.binarySATLanguage (word s yes)=yes := by
  apply Bool.eq_iff_iff.mpr
  rw [HistoryCNF.binarySATLanguage_correct,word,HistoryCNF.serialize_sat_iff]
  exact ⟨fun ⟨a,h⟩=>((eval_iff s yes a).mp h).2,fun h=>⟨s,(eval_iff s yes s).mpr ⟨rfl,h⟩⟩⟩

def packed (s : Signs (n+1)) (yes : Bool) :=
  SpectralRawFormula.pack ((formula s yes).relabel Fin.val)

theorem parsed (s : Signs (n+1)) (yes : Bool) :
    SpectralRawFormula.parse (word s yes)=some (packed s yes) := by
  simp [word,packed,SpectralRawFormula.parse,HistoryCNF.parse_serialize]

private theorem unit_names (s : Signs k) :
    SpectralRawFormula.occurrences ((units s).relabel Fin.val)=List.range k := by
  rw [←List.map_coe_finRange]
  simp [SpectralRawFormula.occurrences,units,CNF.relabel,CNF.Clause.relabel,List.flatMap_map,
    Function.comp_def,List.map_map,←List.map_eq_flatMap]

theorem directory (s : Signs (n+1)) (yes : Bool) : (packed s yes).names=List.range (n+1) := by
  change (n::SpectralRawFormula.occurrences ((units _).relabel Fin.val)).dedup=_
  rw [unit_names,List.dedup_cons_of_mem (by simp),List.Nodup.dedup List.nodup_range]

theorem names (s : Signs (n+1)) (yes : Bool) : (load (word s yes)).names=n+1 := by
  rw [load,parsed]
  exact (congrArg List.length (directory s yes)).trans List.length_range

open private lift_injective relabel_twice from PhysicalPnp.IncidenceBagColorSATMenuRaw

private theorem board_cast (F : Formula k) (h : k=l) : (⟨k,F⟩ : RobustWitness.Board)=⟨l,F.relabel (Fin.cast h)⟩ := by
  subst l;rw [show Fin.cast (rfl : k=k)=id by rfl,CNF.relabel_id]

/-- Both the number of variables and their public packed coordinates agree
with the typed signed units. -/
theorem board (s : Signs (n+1)) (yes : Bool) :
    load (word s yes)=⟨n+1,formula s yes⟩ := by
  let p:=packed s yes
  have len : p.names.length=n+1 := (congrArg List.length (directory s yes)).trans List.length_range
  have id_ (i : Fin p.names.length) : p.names.get i=i.val := by
    simp [p,List.get_eq_getElem,directory]
  have same : p.formula.relabel (Fin.cast len)=formula s yes := by
    apply lift_injective Fin.val Fin.val_injective
    rw [relabel_twice]
    exact (congrArg (fun f=>p.formula.relabel f) (funext (fun i=>(id_ i).symm))).trans (SpectralRawFormula.restore _)
  rw [load,parsed]
  exact (board_cast p.formula len).trans (congrArg (RobustWitness.Board.mk _) same)

theorem packed_eval (s : Signs (n+1)) (yes : Bool) :
    ∀a,(load (word s yes)).source.eval a=true ↔ (∀i,a i=s (Fin.cast (names s yes) i)) ∧ yes=true := by
  have gen (B : RobustWitness.Board) (same : B=⟨n+1,formula s yes⟩) (h : B.names=n+1) :
      ∀a,B.source.eval a=true ↔ (∀i,a i=s (Fin.cast h i)) ∧ yes=true := by
    subst B
    intro a;simpa [funext_iff] using eval_iff s yes a
  exact gen _ (board s yes) (names s yes)

/-- The shared length for all sign strings on n+1 variables and both verdicts. -/
def width (n : ℕ) := 1+(5+2*n.size)+((List.finRange (n+1)).map (fun i=>5+2*i.val.size)).sum

theorem length (s : Signs (n+1)) (yes : Bool) : (word s yes).length=width n := by
  have digits (j : ℕ) : SerializedCNFSize.digits j=j.size :=
    (SerializedCNFSize.digits_spec _).symm.trans (Nat.size_eq_bits_len _)
  rw [word,SerializedCNFSize.exact_size]
  simp [SerializedCNFSize.length,SerializedCNFSize.body,formula,units,width,List.map_map,Function.comp_def,digits,Nat.add_assoc]
  omega

theorem width_le (n : ℕ) : width n≤1+(5+2*n.size)*(n+2) := by
  have sum (is : List (Fin (n+1))) : (is.map (fun i=>5+2*i.val.size)).sum≤(5+2*n.size)*is.length := by
    induction is with
    | nil=>simp
    | cons i is ih=>
      have le_:=Nat.size_le_size (Nat.le_of_lt_succ i.isLt)
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
      omega
  have h:=sum (List.finRange (n+1))
  rw [List.length_finRange] at h
  unfold width;rw [show n+2=(n+1)+1 by omega,Nat.mul_succ];omega

theorem yes_injective (n : ℕ) : Function.Injective (fun s : Signs (n+1)=>word s true) := by
  intro s t eq
  have got:=congrArg HistoryCNF.parse eq
  simp only [word,HistoryCNF.parse_serialize,Option.some.injEq] at got
  have sourceEq:=lift_injective (Fin.val : Fin (n+1)→ℕ) Fin.val_injective got
  have model:=(eval_iff s true s).mpr ⟨rfl,rfl⟩
  rw [sourceEq] at model
  exact ((eval_iff t true s).mp model).1

section Native

open BinarySATRaw (code clauseCode digitsCode)
open VerifierMaskSlots (Phase next)
open private spelled spelling written from PhysicalPnp.FixedSearchLast

private def previous (s : Signs (n+1)) : Formula (n+1) :=
  [(Fin.last n,s (Fin.last n))]::(List.finRange n).map (fun i=>[(i.castSucc,s i.castSucc)])

private theorem formula_split (s : Signs (n+1)) (yes : Bool) :
    formula s yes=previous s++[[(Fin.last n,terminal s yes)]] := by
  simp [formula,previous,units,List.finRange_succ_last,List.map_map,Function.comp_def,Function.update_of_ne]

/-- For a fixed pattern, the two raw inputs disagree only on the sign of
the last unit. Both surrounding binary strings are identical. -/
theorem single_sign (s : Signs (n+1)) : ∃ pre post : Word,∀yes,
    word s yes=pre++terminal s yes::post := by
  refine ⟨VerifierMaskHornPadding.records (spelled (previous s))++[true,true],
    digitsCode n.bits++[false,false],fun yes=>?_⟩
  rw [word,formula_split,←written]
  rw [show spelled (previous s++[[(Fin.last n,terminal s yes)]])=spelled (previous s)++[[(n.bits,terminal s yes)]] by simp [spelled,spelling]]
  rw [←VerifierMaskHornPadding.concat,List.append_assoc]
  apply congrArg (VerifierMaskHornPadding.records (spelled (previous s))++·)
  change true::true::terminal s yes::((digitsCode n.bits++[false])++[false])=_
  simp [List.append_assoc]

private abbrev Seen := Option Bool×Bool
private def observe (u : Seen) (b : Bool) : Seen := (some (u.1.getD b),b)
private def advance (s : Phase×Seen) (b : Bool) : Phase×Seen :=
  (next s.1 b,if s.1=.sign then observe s.2 b else s.2)

private theorem digits (ds : Word) (u : Seen) : (digitsCode ds).foldl advance (.tag,u)=(.clause,u) := by
  induction ds with
  | nil=>rfl
  | cons b r ih=>exact ih

private theorem row (c : List BinarySATRaw.Literal) (u : Seen) :
    (clauseCode c).foldl advance (.clause,u)=(.top,(c.map Prod.snd).foldl observe u) := by
  induction c generalizing u with
  | nil=>rfl
  | cons l ls ih=>
    change ((l.2::digitsCode l.1)++clauseCode ls).foldl advance (.sign,u)=_
    rw [List.foldl_append]
    change (clauseCode ls).foldl advance ((digitsCode l.1).foldl advance (.tag,observe u l.2))=_
    rw [digits,ih];rfl

private theorem signs (R : BinarySATRaw.Formula) (u : Seen) :
    (code R).foldl advance (.top,u)=(.stop,(R.flatMap (List.map Prod.snd)).foldl observe u) := by
  induction R generalizing u with
  | nil=>rfl
  | cons c cs ih=>
    change (clauseCode c++code cs).foldl advance (.clause,u)=_
    rw [List.foldl_append,row,ih,List.flatMap_cons,List.foldl_append]

private theorem known_first (ds : Word) (a b : Bool) : (ds.foldl observe (some a,b)).1=some a := by
  induction ds generalizing b with
  | nil=>rfl
  | cons c cs ih=>exact ih c

private def finish (s : Phase×Seen) := decide (s.2.1=some s.2.2)

/-- A single forward pass retains the first sign and the most recent sign. -/
def read (w : Word) := finish (w.foldl advance (.top,none,false))

private theorem typed_signs (s : Signs (n+1)) (yes : Bool) :
    (spelled (formula s yes)).flatMap (List.map Prod.snd)=
      s (Fin.last n)::((List.finRange n).map (fun i=>s i.castSucc)++[terminal s yes]) := by
  simp [formula,units,spelled,spelling,List.flatMap_map,Function.comp_def,
    ←List.map_eq_flatMap,List.finRange_succ_last,List.map_map,Function.update_of_ne]

theorem read_word (s : Signs (n+1)) (yes : Bool) : read (word s yes)=yes := by
  rw [read,word,←written,signs,typed_signs]
  change finish (.stop,(((List.finRange n).map (fun i=>s i.castSucc)++[terminal s yes]).foldl observe
    (some (s (Fin.last n)),s (Fin.last n))))=yes
  rw [List.foldl_append]
  simp only [List.foldl_cons,List.foldl_nil,finish,observe,known_first,Option.getD_some,Option.some.injEq]
  cases yes <;> cases h:s (Fin.last n) <;> simp [terminal,h]

/-- The same raw-tape machine decides every member of this public family
in one transition per bit plus the delimiter transition. -/
theorem native : ∃M : Machine,∀ n (s : Signs (n+1)) (yes : Bool),
    let x:=word s yes
    (M.run (M.initial x []) (x.length+1)).control=.halt yes := by
  obtain ⟨M,runs⟩:=FiniteObservation.linear_scanner (.top,none,false) advance finish
  exact ⟨M,fun _ s yes=>(runs _).trans (congrArg Control.halt (read_word s yes))⟩

end Native
end PhysicalPnp.FoldedSAT.ProbeFiles
