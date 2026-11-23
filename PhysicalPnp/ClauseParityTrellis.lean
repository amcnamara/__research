import PhysicalPnp.ClauseParityVerifier
import PhysicalPnp.ParityTrellisSearchBudget

/-! Minimize the original public formula with a table that retains only
attainable and completable partial syndromes in the collector's term order. -/

namespace PhysicalPnp.ClauseParityTrellis

open LocalReferenceSpin (Formula)
open ClauseParityEnergy (moving supports desired weights errors)
open ClauseParitySearch (column_syndrome errors_feasible realize_error)
open ParityBasis (compile add zero)

def fixTerms (ts : ClauseWalsh.Terms n) : Fin n→Bool :=
  let P := compile (supports ts)
  let b := desired ts
  match ParityTrellisSearch.search P.columns (weights ts) (P.syndrome b) with
  | some r => P.recover (add b r.read)
  | none => zero n

theorem cheapest (ts : ClauseWalsh.Terms n) (x : Fin n→Bool) :
    ClauseParityEnergy.loss (weights ts) (errors ts (fixTerms ts))≤
      ClauseParityEnergy.loss (weights ts) (errors ts x) := by
  let P := compile (supports ts)
  let b := desired ts
  obtain ⟨r,hit⟩ := ParityTrellisSearch.complete P.columns (weights ts) (P.syndrome b) b (column_syndrome P b)
  obtain ⟨ok,eq⟩ := ParityTrellisSearch.sound P.columns (weights ts) (P.syndrome b) r hit
  have rc := (column_syndrome P r.read).symm.trans ok
  have le := ParityTrellisSearch.optimal P.columns (weights ts) (P.syndrome b) r hit _ (errors_feasible ts x)
  rw [eq] at le
  change ClauseParityEnergy.loss _ (errors ts (match ParityTrellisSearch.search P.columns (weights ts)
    (P.syndrome b) with | some r=>P.recover (add b r.read) | none=>zero n))≤_
  rw [hit]
  change ClauseParityEnergy.loss _ (errors ts (P.recover (add b r.read)))≤_
  rw [realize_error ts _ rc]
  exact le

def minimizer (F : Formula n) := fixTerms (moving (ClauseWalsh.table F))

theorem minimum (F : Formula n) (x : Fin n→Bool) :
    EqualityChainCut.violations F (minimizer F)≤EqualityChainCut.violations F x := by
  have less := cheapest (moving (ClauseWalsh.table F)) x
  have scaled : ClauseWalsh.scale F*(EqualityChainCut.violations F (minimizer F):ℤ)≤
      ClauseWalsh.scale F*(EqualityChainCut.violations F x:ℤ) := by
    simp only [ClauseParityEnergy.scaled_cost]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr less) (by decide)) _
  exact Int.ofNat_le.mp (le_of_mul_le_mul_left scaled (ClauseWalsh.scale_pos F))

theorem same_energy (F : Formula n) :
    EqualityChainCut.violations F (minimizer F)=EqualityChainCut.violations F (ClauseParitySearch.minimizer F) :=
  Nat.le_antisymm (minimum F _) (ClauseParitySearch.minimum F _)

theorem decision (F : Formula n) : F.eval (minimizer F)=ClauseParitySearch.decision F := by
  apply Bool.eq_iff_iff.mpr
  simp only [ClauseParitySearch.decision,←EqualityChainCut.zero_violations,same_energy]

end PhysicalPnp.ClauseParityTrellis
