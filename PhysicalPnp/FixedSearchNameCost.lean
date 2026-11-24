import PhysicalPnp.FixedSearchWork
import PhysicalPnp.FixedSearchObservation
import Mathlib.Data.List.FinRange

/-! The checked search after dense renaming has constant guest horizon
and constant metered effort on arbitrary pairs of opposite signed units.
The raw name comparison must already have happened at the parsing boundary. -/
namespace PhysicalPnp.FixedSearch.NameCost

open SpectralRawFormula Std.Sat
open private row slot from PhysicalPnp.SpectralRawFormula
open private frame emitLiteral emitFormula from PhysicalPnp.HistoryCNF

def pairFile (a b : Word) := BinarySATRaw.code [[(a,false)],[(b,true)]]
def name (a : Word) := a.foldr Nat.bit 0

def distinctForm : CNF (Fin 2) := [[(0,false)],[(1,true)]]
def sameForm : CNF (Fin 1) := [[(0,false)],[(0,true)]]

theorem parse_pair (a b : Word) : parse (pairFile a b) = some (if name a=name b then
    (⟨[name a],sameForm⟩ : Packed) else ⟨[name a,name b],distinctForm⟩) := by
  rw [parse,pairFile,BinarySATRaw.parse_code]
  change some (pack [[(name a,false)],[(name b,true)]]) = _
  by_cases same : name a=name b
  · rw [if_pos same,same]
    apply congrArg some
    unfold pack
    dsimp only
    rw [show names [[(name b,false)],[(name b,true)]]=[name b] by simp [names,occurrences,List.dedup]]
    apply congrArg (Packed.mk _)
    simp [row,slot,sameForm,List.idxOf_cons]
  · rw [if_neg same]
    apply congrArg some
    unfold pack
    dsimp only
    rw [show names [[(name a,false)],[(name b,true)]]=[name a,name b] by
      simp [names,occurrences,List.dedup,same]]
    apply congrArg (Packed.mk _)
    simp [row,slot,distinctForm,List.idxOf_cons,List.filterMap_cons,beq_eq_decide,same,Ne.symm same]

def separate := pairFile [] [true]
def equal := pairFile [] []

private theorem reference (a b : Word) (tab : Program.Table) (u : ℕ) :
    Work.attempt tab u (pairFile a b) = Work.attempt tab u (if name a=name b then equal else separate) := by
  have yes : name []=name [] := rfl
  have no : name []≠name [true] := by decide
  by_cases same : name a=name b
  · simp only [if_pos same,equal,Work.attempt,parse_pair,if_pos yes,if_true]
    rfl
  · simp only [if_neg same,separate,Work.attempt,parse_pair,if_neg no,if_false]
    rfl

theorem normalized (t : ℕ) (a b : Word) :
    Work.measured t (pairFile a b) = Work.measured t (if name a=name b then equal else separate) := by
  unfold Work.measured Work.round
  congr 1
  funext u
  congr 1
  funext i
  exact reference a b (catalog i) u

def predictor := probe 3 (some false)
def horizon := index predictor + 4

private theorem fourth (F : CNF (Fin 2)) (i : Fin 2) :
    (HistoryCNF.serialize (pin F i false))[3]? = some (decide (i≠0)) := by
  fin_cases i <;> simp [pin,HistoryCNF.serialize,CNF.relabel,CNF.Clause.relabel,emitFormula,frame,emitLiteral]

private theorem guess (F : CNF (Fin 2)) (i : Fin 2) : Program.answer (Program.source predictor) horizon
    (HistoryCNF.serialize (pin F i false)) = decide (i=0) := by
  let x := HistoryCNF.serialize (pin F i false)
  have stop : (predictor.run (predictor.initial x []) 4).control = .halt (x[3]? == some false) :=
    probe_halts 3 (some false) x
  have sim := Program.simulate_halt predictor x (show 4≤horizon by unfold horizon; omega) stop
  rw [Program.decode_spelling] at sim
  refine sim.trans ?_
  change ((HistoryCNF.serialize (pin F i false))[3]? == some false) = decide (i=0)
  rw [fourth]
  by_cases e : i=0 <;> simp [e]

private theorem hit : (search horizon separate).isSome = true := by
  apply (search_hits ..).mpr
  refine ⟨horizon,le_rfl,(stage_hits ..).mpr ⟨index predictor,by unfold horizon; omega,?_⟩⟩
  rw [catalog_index,trial]
  have parsed : parse separate = some ⟨[0,1],distinctForm⟩ := by
    rw [separate,parse_pair,if_neg (by decide)]
    rfl
  rw [parsed]
  have indices : List.finRange [0,1].length = ([0,1] : List (Fin 2)) := by decide
  simp only [Option.bind,indices,choose,guess]
  rfl

theorem pair_yes (a b : Word) : HistoryCNF.BinarySAT (pairFile a b) ↔ name a≠name b := by
  rw [SpectralRawFormula.parse_sat,parse_pair]
  by_cases same : name a=name b
  · simp only [if_pos same,Option.some.injEq,exists_eq_left',ne_eq,same,not_true_eq_false]
    simp [sameForm,CNF.eval,CNF.Clause.eval]
  · simp only [if_neg same,Option.some.injEq,exists_eq_left',ne_eq,same,if_false,not_false_eq_true,iff_true]
    change ∃ z : Fin 2→Bool, distinctForm.eval z = true
    exact ⟨fun (i : Fin 2)=>decide (i≠0),rfl⟩

/-- A fixed stage is correct on all lengths, including different binary
spellings of the same number. The two possible accounting traces are bounded
by a constant independent of raw length. -/
theorem constant_cost : ∃ t K : ℕ, ∀ a b : Word,
    ((search t (pairFile a b)).isSome = true ↔ name a≠name b) ∧ (Work.measured t (pairFile a b)).2 ≤ K := by
  refine ⟨horizon,max (Work.measured horizon equal).2 (Work.measured horizon separate).2,fun a b => ?_⟩
  constructor
  · refine ⟨fun ok => (pair_yes a b).mp (yes_of_hit ok),fun different => ?_⟩
    have trace := congrArg Prod.fst (normalized horizon a b)
    rw [Work.agrees,if_neg different,Work.agrees] at trace
    rw [trace]
    exact hit
  · rw [normalized]
    split <;> omega

end PhysicalPnp.FixedSearch.NameCost
