import PhysicalPnp.ClauseFrontierForestSearch
import PhysicalPnp.ClauseFrontierSupportMarginal
import PhysicalPnp.TourSwitchClauseFilter
import PhysicalPnp.TourSwitchClauseReturns

/-! A certified calculation of overlaps evaluates the old physical targets
directly from the public formula. No return traces or independently prepared
visible states are inputs to this reader. -/
namespace PhysicalPnp.ClauseFrontierForest

open Std.Sat
open private spelled written from PhysicalPnp.FixedSearchLast

def count? (F : CNF (Fin n)) : Option ℕ :=
  let P := plan F
  if P.certified then some (lower P (ClauseFrontierAffine.constraints F)) else none

theorem counted (F : CNF (Fin n)) (k : ℕ) (got : count? F = some k) : (models F).card = k := by
  unfold count? at got
  dsimp only at got
  split at got
  next ok => exact ((minimum_spec F).2 ok).symm.trans (Option.some.inj got)
  next => contradiction

theorem mode_trace (F : CNF (Fin n)) (k : ℕ) (got : count? F = some k) :
    LinearMap.trace ℂ _ (TourSwitchClauseRouter.filterLine F) = (k:ℂ) := by
  rw [TourSwitchClauseRouter.filter_trace]
  exact congrArg Nat.cast (counted F k got)

theorem returns (F : CNF (Fin n)) (k : ℕ) (got : count? F = some k)
    (table : Vector ℕ (TourSwitchClauseRouter.D F+1)) (observed : ∀ t : Fin (TourSwitchClauseRouter.D F+1),
      0<t.val → (table.get t:ℂ)=TourSwitchClauseRouter.powerTrace F t.val) :
    TourSwitchClauseRouter.readReturns (TourSwitchClauseRouter.D F) table = k :=
  (TourSwitchClauseRouter.readPowerTraces F table observed).trans (counted F k got)

theorem population (F : CNF (Fin n)) (k : ℕ) (got : count? F = some k) :
    ClauseFrontierSupportReadout.Occupancy.falseMass F = k / ((2:ℝ)^n+k) := by
  unfold ClauseFrontierSupportReadout.Occupancy.falseMass
  rw [ClauseFrontierSupportReadout.Occupancy.fiber_off,ClauseFrontierSupportReadout.Occupancy.fiber_on]
  change (models F).card / ((2^n:ℕ) + (models F).card : ℝ) = _
  rw [counted F k got]
  norm_cast

theorem support (F : CNF (Fin n)) (k : ℕ) (got : count? F = some k) :
    ClauseFrontierSupportReadout.response (spelled F) = if 0<k then 1 else 1/2 := by
  rw [ClauseFrontierSupportReadout.response_eq,written]
  have eq : HistoryCNF.binarySATLanguage (HistoryCNF.serialize F)=true ↔ 0<k := by
    rw [HistoryCNF.binarySATLanguage_correct,HistoryCNF.serialize_sat_iff,←counted F k got,Finset.card_pos]
    simp [models,Finset.Nonempty]
  by_cases pos : 0<k
  · simp [pos,eq.mpr pos]
  · simp [pos,Bool.eq_false_iff.mpr (fun h => pos (eq.mp h))]

theorem native_iff : InP (fun w => (raw w).isSome) ↔ PEqualsNP := by
  rw [show (fun w => (raw w).isSome) = HistoryCNF.binarySATLanguage from funext raw_verdict]
  exact HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ClauseFrontierForest
