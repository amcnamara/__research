import PhysicalPnp.ClauseParityVerifier
import PhysicalPnp.ParityTrellisSearchBudget

/-! Minimize the original public formula with a table that retains only
attainable and completable partial syndromes in the collector's term order. -/

namespace PhysicalPnp.ClauseParityTrellis

open LocalReferenceSpin (Formula)
open ClauseParityEnergy (moving supports desired weights errors)
open ClauseParitySearch (column_syndrome errors_feasible realize_error)
open ParityBasis (compile add zero)

def fixTermsVector (ts : ClauseWalsh.Terms n) : Vector Bool n :=
  let P := compile (supports ts)
  let b := desired ts
  match P.withInputs b (fun cols target=>ParityTrellisSearch.search cols (weights ts) target) with
  | some r => P.recoverVector (add b r.read)
  | none => Vector.replicate n false

def fixTerms (ts : ClauseWalsh.Terms n) : Fin n→Bool := (fixTermsVector ts).get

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
  have picked : fixTerms ts=P.recover (add b r.read) := by
    unfold fixTerms fixTermsVector
    dsimp only
    rw [ParityBasis.Plan.withInputs_eq]
    change (match ParityTrellisSearch.search P.columns (weights ts) (P.syndrome b) with
      | some r=>P.recoverVector (add b r.read) | none=>Vector.replicate n false).get=_
    rw [hit]
    rfl
  rw [picked,realize_error ts _ rc]
  exact le

def minimizerVector (F : Formula n) := fixTermsVector (moving (ClauseWalsh.table F))

def minimizer (F : Formula n) := (minimizerVector F).get

def decideFormula (F : Formula n) : Bool :=
  let x := minimizerVector F
  F.eval x.get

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
  change (F.eval (minimizer F)=true ↔ F.eval (ClauseParitySearch.minimizer F)=true)
  simp only [←EqualityChainCut.zero_violations,same_energy]

theorem decideFormula_correct (F : Formula n) : decideFormula F=true ↔ ∃ x,F.eval x=true := by
  change F.eval (minimizer F)=true ↔ _
  rw [decision,ClauseParitySearch.decision_correct]

end PhysicalPnp.ClauseParityTrellis
