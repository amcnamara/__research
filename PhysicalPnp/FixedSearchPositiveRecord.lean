import PhysicalPnp.FixedSearchEscape
import PhysicalPnp.FixedSearchPositiveMirror
import PhysicalPnp.FixedSearchPortBudget

/-! The positive crossing lower bound and the physical witness-search
resource criterion on the same inputs. A single ordinary guest recovers
the final unit assignment on every satisfiable file in this family. -/
namespace PhysicalPnp.FixedSearch.Positive

open Crossing.Files (Payload)
open PhysicalRace (Bench record costPolynomial)

noncomputable def stageClock := deadline Last.machine Last.clock

private theorem data_units (a : Payload n) : units a=Padded.units a := by
  simp only [units,QuantumCoolingPinned.formula,ProductFieldCyclic.units,Padded.units,List.ofFn_eq_map]

private theorem trailing (a b : Payload n) : formula a b=(halfFormula a++pad n)++Padded.units b := by
  rw [formula]
  change halfFormula a++(pad n++units b)=_
  rw [data_units,List.append_assoc]

theorem catalog_decides (a b : Payload n) :
    (search (stageClock.eval (file a b).length) (file a b)).isSome = HistoryCNF.binarySATLanguage (file a b) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · exact fun hit=>HistoryCNF.binarySATLanguage_correct _ |>.mpr (yes_of_hit hit)
  · intro yes
    have same : a=b := decide_eq_true_eq.mp ((sat a b).symm.trans yes)
    subst b
    let pre := halfFormula a++pad n
    have fixed : (pre++Padded.units a).eval a=true := by
      rw [←trailing]
      exact (model_iff a a a).mpr ⟨rfl,rfl⟩
    unfold file
    rw [trailing]
    exact Padded.units_hit pre a fixed _ le_rfl

/-- The same two polynomials work for every assignment length, every
raw input in both halves, and every allowed physical fault history. -/
theorem record_ceiling (ok : e+s≤239) (bch : Bench e s) (a b : Payload n) :
    let x := file a b
    (record bch (stageClock.eval x.length) x).1.isSome=HistoryCNF.binarySATLanguage x ∧
      (record bch (stageClock.eval x.length) x).2 ≤ (costPolynomial stageClock).eval x.length := by
  refine ⟨?_,?_⟩
  · simpa only [record,PhysicalRace.measure_agrees PhysicalRace.portCost ok] using catalog_decides a b
  · rw [PhysicalRace.cost_eval]
    exact PhysicalRace.record_bound ..

/-- One and the same uniquely satisfiable raw file simultaneously exhibits
the one-head lower bound and a verified polynomial physical witness record. -/
theorem same_satisfiable_file (M : Machine) (n : ℕ) (large : Crossing.bits M<n)
    (decides : ∀x,∃t,(M.run (M.initial x []) t).control=.halt (HistoryCNF.binarySATLanguage x))
    (ok : e+s≤239) (board : Bench e s) :
    ∃a : Payload n, let x := file a a; let L := x.length
      checkCandidate x=true ∧ (record board (stageClock.eval L) x).1.isSome=true ∧
      (record board (stageClock.eval L) x).2 ≤ (costPolynomial stageClock).eval L ∧
      ∀t,(M.run (M.initial x []) t).control=.halt true →
        (L-1)^2 ≤ 16*Crossing.bits M*(26+12*L.size)*t := by
  obtain ⟨a,yes,_,lower⟩ := raw_bit_cost M n large decides
  obtain ⟨found,small⟩ := record_ceiling ok board a a
  exact ⟨a,(check_complete a a).trans yes,found.trans yes,small,lower⟩

end PhysicalPnp.FixedSearch.Positive
