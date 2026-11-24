import PhysicalPnp.QuantumSearchDecision
import PhysicalPnp.FiniteObservation
import PhysicalPnp.LastSymbolMachine

/-! Matched SAT words for empty versus uniquely marked search. Their signed
CNF descriptions admit one uniform finite-state tape computation, even
when deciding from a phase oracle alone requires exponentially many calls. -/

namespace PhysicalPnp.QuantumSearchDecisionRaw

open Std.Sat (CNF)
open QuantumCoolingPinned (Bits Phase scan)
open private signs from PhysicalPnp.QuantumCoolingPinned
open private frame emitLiteral emitFormula framed_bits_length from PhysicalPnp.HistoryCNF

def formula (w : Bits (n+1)) (b : Bool) : CNF (Fin (n+1)) :=
  QuantumCoolingPinned.formula w ++ [[(0,b)]]

def raw (w : Bits (n+1)) (b : Bool) := HistoryCNF.serialize (formula w b)

theorem accepts (w x : Bits (n+1)) (b : Bool) :
    (formula w b).eval x=true ↔ x=w ∧ w 0=b := by
  have single : CNF.eval x ([[(0,b)]] : CNF (Fin (n+1)))=(x 0==b) := by simp [CNF.eval,CNF.Clause.eval]
  rw [formula,CNF.eval_append,Bool.and_eq_true,QuantumCoolingPinned.model_iff,single,beq_iff_eq]
  constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩

theorem decision (w : Bits (n+1)) (b : Bool) :
    HistoryCNF.binarySATLanguage (raw w b)=true ↔ w 0=b := by
  rw [raw,HistoryCNF.binarySATLanguage_correct,HistoryCNF.serialize_sat_iff]
  simp only [accepts]
  exact ⟨fun ⟨_,_,h⟩=>h,fun h=>⟨w,rfl,h⟩⟩

private def ending : Word := (frame (fun x=>[x]) (0:ℕ).bits ++ [false]) ++ [false]

private theorem ending_size : ending.length=3 := by
  simp [ending,framed_bits_length]

/-- Only the last sign changes. Three framing bits follow it. -/
theorem single_bit (w : Bits (n+1)) : ∃pre : Word, ∀b,raw w b=pre++(b::ending) := by
  have appendUnit (f : CNF ℕ) : ∃pre : Word, ∀b,emitFormula (f++[[(0,b)]])=pre++(b::ending) := by
    induction f with
    | nil => exact ⟨[true,true],fun _=>rfl⟩
    | cons c f ih =>
      obtain ⟨p,h⟩ := ih
      exact ⟨true::(frame emitLiteral c++p),fun b=>by
        change true::(frame emitLiteral c++emitFormula (f++[[(0,b)]]))=_
        rw [h,List.cons_append,List.append_assoc]⟩
  simpa [raw,formula,HistoryCNF.serialize,CNF.relabel,CNF.Clause.relabel] using
    appendUnit ((QuantumCoolingPinned.formula w).relabel Fin.val)

theorem same_length (w : Bits (n+1)) (a b : Bool) : (raw w a).length=(raw w b).length := by
  obtain ⟨pre,eq⟩ := single_bit w
  simp [eq]

theorem signs_on_tape (w : Bits (n+1)) (b : Bool) :
    (scan .top (raw w b)).1=List.ofFn w++[b] := by
  have src := (QuantumCoolingPinned.ordinary_witness w).1
  rw [HistoryCNF.serialize,signs] at src
  rw [raw,HistoryCNF.serialize,signs]
  simpa [formula,CNF.relabel,List.map_append,List.flatMap_append] using
    congrArg (fun xs : Word=>xs++[b]) src

abbrev Memory := Option Bool × Bool

def latch (q : Memory) (b : Bool) : Memory := (some (q.1.getD b),b)

def step (q : Phase × Memory) (b : Bool) : Phase × Memory :=
  (QuantumCoolingPinned.next q.1 b,if q.1=.sign then latch q.2 b else q.2)

def result (q : Phase × Memory) := q.2.1==some q.2.2

def read (src : Word) := result (src.foldl step (.top,none,false))

private theorem latch_scan (src : Word) (p : Phase) (s : Memory) :
    (src.foldl step (p,s)).2=((scan p src).1).foldl latch s := by
  induction src generalizing p s with
  | nil => rfl
  | cons b bs ih =>
    by_cases eq : p=.sign <;> simp [List.foldl,scan,step,eq,ih]

private theorem keep (bs : Word) (a b : Bool) : (bs.foldl latch (some a,b)).1=some a := by
  induction bs generalizing b with
  | nil => rfl
  | cons x bs ih => exact ih x

theorem one_pass (w : Bits (n+1)) (b : Bool) : read (raw w b)=(w 0==b) := by
  change ((List.foldl step (.top,none,false) (raw w b)).2.1==some
    (List.foldl step (.top,none,false) (raw w b)).2.2)=_
  rw [latch_scan,signs_on_tape,List.foldl_append,List.ofFn_succ]
  simp [List.foldl,latch,keep]

private instance : Fintype Phase :=
  ⟨{.top,.clause,.sign,.tag,.digit,.done},fun p=>by cases p <;> decide⟩

/-- A fixed ordinary machine for all widths and both signs. Its total language
on other binary words is defined by the same scanner. -/
theorem native : ∃M : Machine, ∀src : Word,
    (M.run (M.initial src []) (src.length+1)).control=.halt (read src) :=
  FiniteObservation.linear_scanner (Phase.top,none,false) step result

theorem native_verdict : ∃M : Machine, ∀(n : ℕ) (w : Bits (n+1)) (b : Bool),
    let src := raw w b
    (M.run (M.initial src []) (src.length+1)).control=.halt (HistoryCNF.binarySATLanguage src) := by
  obtain ⟨M,h⟩ := native
  refine ⟨M,fun n w b=>?_⟩
  dsimp only
  rw [h,one_pass]
  exact congrArg Control.halt (Bool.eq_iff_iff.mpr (beq_iff_eq.trans (decision w b).symm))

/-- A signal moving at one tape square per tick has to reach the changed
literal. The lower and upper bounds differ by four native transitions. -/
theorem travel (M : Machine) (w : Bits (n+1)) (ty tn : ℕ)
    (yes : (M.run (M.initial (raw w (w 0)) []) ty).control=.halt true)
    (no : (M.run (M.initial (raw w (!w 0)) []) tn).control=.halt false) :
    (raw w (w 0)).length≤ty+3 ∧ (raw w (!w 0)).length≤tn+3 := by
  obtain ⟨pre,h⟩ := single_bit w
  rw [h] at yes no ⊢
  have same (t : ℕ) (early : t≤pre.length) :=
    LastSymbolControl.prefix_control M pre (w 0::ending) ((!w 0)::ending) t early
  have farY : pre.length<ty := by
    by_contra! early
    have fail := M.halt_unique _ ((same ty early).symm.trans yes) no
    contradiction
  have farN : pre.length<tn := by
    by_contra! early
    have fail := M.halt_unique _ yes ((same tn early).trans no)
    contradiction
  simp only [h,List.length_append,List.length_cons,ending_size]
  omega


end PhysicalPnp.QuantumSearchDecisionRaw
