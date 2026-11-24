import PhysicalPnp.QuantumRawParityChain
import PhysicalPnp.QuantumCoolingPinned
import PhysicalPnp.FiniteObservation

/-! A fixed finite-state tape machine decides the chain promise in one
sequential pass. Four literal polarities describe each signed edge. The
second of them is its independent program sign. Framing distinguishes these
polarity bits from the variable names without knowing the width in advance. -/
namespace PhysicalPnp.QuantumRawParity
open QuantumCoolingPinned (Phase scan)
open ClauseOverlapLadder (total)
open Std.Sat (CNF)
open private signs from PhysicalPnp.QuantumCoolingPinned
open private scanMachine scan_prefix scan_result from PhysicalPnp.FiniteObservation
open private emitFormula from PhysicalPnp.HistoryCNF

def edgeSigns (b : Bool) : Word := [true,b,false,!b]

theorem signed_stream (x : Bits m) :
    (scan .top (word x)).1=[false]++(List.ofFn x).flatMap edgeSigns++[true] := by
  have values (F : Symbolic m (m+1)) : ((instantiate x F).relabel Fin.val).flatMap (List.map Prod.snd)=
      F.flatMap (fun c=>c.map (fun l=>l.2.read x)) := by
    simp [instantiate,CNF.relabel,CNF.Clause.relabel,List.flatMap_map,List.map_map,Function.comp_def]
  have one (i : Fin m) : (edges i).flatMap (fun c=>c.map (fun l=>l.2.read x))=edgeSigns (x i) := by
    simp [edges,Source.read,edgeSigns]
  have inner (is : List (Fin m)) : (is.flatMap edges).flatMap (fun c=>c.map (fun l=>l.2.read x))=
      (is.map x).flatMap edgeSigns := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons,List.flatMap_append,List.map_cons,one,ih]
  rw [word,HistoryCNF.serialize,signs,chain,values]
  simp only [rows,List.flatMap_append,inner,List.ofFn_eq_map]
  rfl

abbrev Counter := Fin 4 × Bool

def signStep (q : Counter) (b : Bool) : Counter := (q.1+1,if q.1=2 then q.2 ^^ b else q.2)

def step (q : Phase × Counter) (b : Bool) : Phase × Counter :=
  (QuantumCoolingPinned.next q.1 b,if q.1=.sign then signStep q.2 b else q.2)

def ordinary (src : Word) := (src.foldl step (.top,0,false)).2.2

private theorem tracked (src : Word) (p : Phase) (q : Counter) :
    (src.foldl step (p,q)).2=((scan p src).1).foldl signStep q := by
  induction src generalizing p q with
  | nil => rfl
  | cons b bs ih => by_cases hit : p=.sign <;> simp [step,scan,List.foldl,hit,ih]

private theorem period (acc b : Bool) : (edgeSigns b).foldl signStep (1,acc)=(1,acc ^^ b) := by
  cases acc <;> cases b <;> rfl

private theorem edge_stream (bs : Word) (acc : Bool) :
    (bs.flatMap edgeSigns).foldl signStep (1,acc)=(1,acc ^^ bs.foldr Bool.xor false) := by
  induction bs generalizing acc with
  | nil => cases acc <;> rfl
  | cons b bs ih => rw [List.flatMap_cons,List.foldl_append,period,ih,List.foldr_cons,Bool.xor_assoc]

private theorem total_eq (x : Bits m) : (List.ofFn x).foldr Bool.xor false=total x := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.ofFn_succ,List.foldr_cons,ClauseOverlapLadder.total,ih]; rfl

theorem one_pass (x : Bits m) : ordinary (word x)=HistoryCNF.binarySATLanguage (word x) := by
  rw [decision]
  change ((List.foldl step (.top,0,false) (word x)).2).2=_
  rw [tracked,signed_stream,List.foldl_append,List.foldl_append]
  change (signStep (((List.ofFn x).flatMap edgeSigns).foldl signStep (1,false)) true).2=_
  rw [edge_stream,total_eq]
  cases total x <;> rfl

private def phaseIndex : Phase ≃ Fin 6 where
  toFun
    | .top=>0 | .clause=>1 | .sign=>2 | .tag=>3 | .digit=>4 | .done=>5
  invFun i := match i.val with
    | 0=>.top | 1=>.clause | 2=>.sign | 3=>.tag | 4=>.digit | _=>.done
  left_inv p := by cases p <;> rfl
  right_inv i := by fin_cases i <;> rfl

private def code : Phase×Counter ≃ Fin 48 :=
  (phaseIndex.prodCongr (((Equiv.refl (Fin 4)).prodCongr finTwoEquiv.symm).trans finProdFinEquiv)).trans finProdFinEquiv

private def advance (i : Fin 48) (b : Bool) := code (step (code.symm i) b)
private def answer (i : Fin 48) := (code.symm i).2.2

/-- This finite table has 48 live states and uses no auxiliary tape symbols. -/
def machine := scanMachine (q:=47) advance answer

theorem machine_size : machine.extraStates+1=48 ∧ machine.workSymbols=0 := ⟨rfl,rfl⟩

private theorem simulate (src : Word) (i : Fin 48) :
    code.symm (src.foldl advance i)=src.foldl step (code.symm i) := by
  induction src generalizing i with
  | nil => rfl
  | cons b bs ih => simp [List.foldl,advance,ih]

theorem halts (src : Word) :
    (machine.run (machine.initial src []) (src.length+1)).control=.halt (ordinary src) := by
  have sim := congrArg (fun q : Phase×Counter=>q.2.2) (simulate src 0)
  exact (scan_result (q:=47) advance answer src).trans (congrArg Control.halt sim)

theorem scanning (src : Word) (t : ℕ) (before : t≤src.length) :
    ∃q,(machine.run (machine.initial src []) t).control=.live q ∧
      (machine.run (machine.initial src []) t).pos=(t:ℤ) := by
  have same := scan_prefix (q:=47) advance answer src t before
  change machine.run (machine.initial src []) t=_ at same
  rw [same]
  exact ⟨_,rfl,rfl⟩

theorem first_halt (x : Bits m) (t : ℕ) (b : Bool) :
    (machine.run (machine.initial (word x) []) t).control=.halt b ↔
      (word x).length+1≤t ∧ HistoryCNF.binarySATLanguage (word x)=b := by
  have done := (halts (word x)).trans (congrArg Control.halt (one_pass x))
  constructor
  · intro hit
    by_cases early : t≤(word x).length
    · obtain ⟨q,hq,_⟩ := scanning _ _ early
      rw [hq] at hit
      contradiction
    · exact ⟨by omega,machine.halt_unique _ done hit⟩
  · rintro ⟨enough,rfl⟩
    exact machine.halt_persists _ enough done

/-- The single fixed machine works for every m, including the contradictory
pair of endpoints with no intermediate signs. -/
theorem native : ∃M : Machine,∀(m : ℕ) (x : Bits m),
    (M.run (M.initial (word x) []) ((word x).length+1)).control=.halt (HistoryCNF.binarySATLanguage (word x)) :=
  ⟨machine,fun _ x=>(first_halt x _ _).mpr ⟨le_rfl,rfl⟩⟩

end PhysicalPnp.QuantumRawParity
