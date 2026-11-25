import PhysicalPnp.AnchoredPhaseGridPins
import PhysicalPnp.FixedSearchLightCone
import PhysicalPnp.Locality

/-! A permutation of four unit clauses moves the decisive address bit to
exactly six cells from the end of the input. The same SAT comparison then
has a linear acquisition time at the origin for any radius-one law. -/
namespace PhysicalPnp.AnchoredPhaseGrid.Latency

open Std.Sat (CNF)
open private point token from PhysicalPnp.AnchoredPhaseGridPins
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF
open private prefix_layout from PhysicalPnp.LastSymbolMachine

def boundary (k : ℕ) (b : Bool) : CNF (Var (k+3)) :=
  Pins.attach (point k 1 0) (point k 1 1) (point k 0 0) (point k 0 (if b then 2 else 1)) []

def late (k : ℕ) (b : Bool) : Word := HistoryCNF.serialize (formula (k+3) ++ boundary k b)

theorem sat (k : ℕ) (b : Bool) : HistoryCNF.BinarySAT (late k b) ↔ b=true := by
  have eq : (HistoryCNF.BinarySAT (late k b) ↔ HistoryCNF.BinarySAT (Pins.matched k b)) := by
    unfold late Pins.matched Pins.word
    rw [HistoryCNF.serialize_sat_iff,HistoryCNF.serialize_sat_iff]
    apply exists_congr
    intro x
    simp [boundary,Pins.attach,CNF.eval,List.all_append,Bool.and_eq_true,and_assoc,and_left_comm,and_comm]
  exact eq.trans (Pins.matched_sat k b)

def common (k : ℕ) : Word :=
  FixedSearch.commonBits (formula (k+3)) ++ token (site (point k 1 0)).val false ++
    token (site (point k 1 1)).val false ++ token (site (point k 0 0)).val true ++ [true,true,true,true]

theorem spelling (k : ℕ) (b : Bool) :
    late k b = common k ++ [b,true,true,false,false,false] := by
  have address (j : Fin 3) : (site (point k 0 j)).val=j.val+1 := by
    simp [site,point,GridWitnessOrder.number,finProdFinEquiv]
  have sent : HistoryCNF.serialize (boundary k b) =
      token (site (point k 1 0)).val false ++ token (site (point k 1 1)).val false ++
      token (site (point k 0 0)).val true ++ token (if b then 3 else 2) true ++ [false] := by
    change HistoryCNF.serialize (Pins.attach _ _ _ _ []) = _
    cases b <;>
      simp [Pins.attach,HistoryCNF.serialize,CNF.relabel,CNF.Clause.relabel,emitFormula,token,frame,
        List.append_assoc,address,show ((2 : Fin 3) : ℕ)=2 by rfl]
  rw [late,FixedSearch.serialize_append,sent]
  have two : Nat.bits 2=[false,true] := by simpa only [Nat.one_bits] using Nat.bit0_bits 1 (by decide)
  have three : Nat.bits 3=[true,true] := by simpa only [Nat.one_bits] using Nat.bit1_bits 1
  cases b <;> simp [common,List.append_assoc,token,frame,emitLiteral,two,three]

theorem length (k : ℕ) (b : Bool) : (late k b).length=(common k).length+6 := by
  simp [spelling]

theorem prefix_grows (k : ℕ) : 4*(k+3)*(k+2) ≤ (common k).length := by
  have certified := FixedSearch.prefix_size (formula (k+3))
  rw [clauses] at certified
  simpa [common] using certified.trans (show (FixedSearch.commonBits (formula (k+3))).length ≤ (common k).length by simp [common])

/-- Each individual halt on either input already costs at least |input|−5
transitions if the machine eventually gives the correct answer on both. -/
theorem tape_latency (M : Machine) (k : ℕ)
    (correct : ∀ b, ∃ u, (M.run (M.initial (late k b) []) u).control=.halt b) (b : Bool) (t : ℕ) (z : Bool)
    (stopped : (M.run (M.initial (late k b) []) t).control=.halt z) : (late k b).length ≤ t+5 := by
  by_contra! early
  rw [length] at early
  have same : (M.run (M.initial (late k b) []) t).control =
      (M.run (M.initial (late k (!b)) []) t).control := by
    rw [spelling k b,spelling k (!b)]
    exact LastSymbolControl.prefix_control M _ _ _ t (by omega)
  obtain ⟨u,first⟩ := correct b
  obtain ⟨v,second⟩ := correct (!b)
  have left := M.halt_unique _ first stopped
  have right := M.halt_unique _ second (same.symm.trans stopped)
  cases b <;> simp_all

/-- A local device with a common observation time needs at least |input|−6
ticks. The bit at distance |input|−6 lies outside every earlier causal cone. -/
theorem origin_latency (D : LocalDevice) (k t : ℕ) (correct : ∀b, D.output (late k b) t=b) :
    (late k true).length ≤ t+6 := by
  by_contra! early
  rw [length] at early
  have same (i : ℤ) (_ : 0-(t:ℤ) ≤ i) (upper : i ≤ 0+(t:ℤ)) :
      D.start (late k true) i = D.start (late k false) i := by
    have before : i < (common k).length := by omega
    apply congrArg (D.load (decide (i=0)))
    rw [spelling k true,spelling k false,prefix_layout _ _ i before,prefix_layout _ _ i before]
  have invisible : D.output (late k true) t = D.output (late k false) t :=
    congrArg D.read (causal_cone D.tick _ _ t 0 same)
  exact Bool.noConfusion ((correct true).symm.trans (invisible.trans (correct false)))

private abbrev Window := Bool × Bool × Bool × Bool × Bool × Bool

private def advance (s : Window) (b : Bool) : Window :=
  (s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,s.2.2.2.2.2,b)

/-- With the promise that the file belongs to the pair, a single tape
scanner attains the linear scale by remembering the last six bits. -/
theorem promised_scanner : ∃ M : Machine, ∀ k b,
    (M.run (M.initial (late k b) []) ((late k b).length+1)).control=.halt b := by
  let start : Window := (false,false,false,false,false,false)
  obtain ⟨M,scan⟩ := FiniteObservation.linear_scanner start advance Prod.fst
  refine ⟨M,fun k b => (scan _).trans ?_⟩
  rw [spelling]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,advance]

end PhysicalPnp.AnchoredPhaseGrid.Latency
