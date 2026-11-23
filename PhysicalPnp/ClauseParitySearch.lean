import PhysicalPnp.ClauseParityEnergy
import PhysicalPnp.ParityBasis
import PhysicalPnp.ParityMinimum
import PhysicalPnp.EqualityChainCut

/-! An exact solver on the public parity supports. Row reduction extracts the
checks, a weighted syndrome decoder repairs the preferred word, and reverse
substitution returns a configuration of the original spins. -/

namespace PhysicalPnp.ClauseParitySearch

open ClauseWalsh (Terms)
open ClauseParityEnergy (desired errors loss moving outcomes supports weights)
open ParityBasis (Plan compile evalRows add zero)
open LocalReferenceSpin (Formula)

def optimizeVector (ts : Terms n) : Vector Bool n :=
  let P := compile (supports ts)
  let want := desired ts
  match P.withInputs want (fun cols target=>ParityMinimum.decode cols (weights ts) target) with
  | some r => P.recoverVector (add want r.read)
  | none => Vector.replicate n false

def optimize (ts : Terms n) : ParityBasis.Word n := (optimizeVector ts).get

theorem column_syndrome (P : Plan n t) (e : ParityBasis.Word t) :
    ParityMinimum.syndrome P.columns e=P.syndrome e :=
  ParityMinimum.of_linear P.syndrome P.syndrome_zero P.syndrome_add e

private theorem outcomes_eval (ts : Terms n) (x : ParityBasis.Word n) :
    outcomes ts x=evalRows (supports ts) x := by
  funext i
  simp [outcomes,List.get_eq_getElem,ParityBasis.evalRows_apply]

theorem errors_feasible (ts : Terms n) (x : ParityBasis.Word n) :
    let P := compile (supports ts)
    ParityMinimum.syndrome P.columns (errors ts x)=P.syndrome (desired ts) := by
  have rep : errors ts x=add (evalRows (supports ts) x) (desired ts) := by
    funext i; simp [errors,outcomes_eval,add]
  dsimp only
  rw [column_syndrome,rep,Plan.syndrome_add,ParityBasis.generated]
  funext i; simp [add,zero]

theorem realize_error (ts : Terms n) (e : ParityBasis.Word (supports ts).length)
    (ok : (compile (supports ts)).syndrome e=(compile (supports ts)).syndrome (desired ts)) :
    errors ts ((compile (supports ts)).recover (add (desired ts) e))=e := by
  have valid : (compile (supports ts)).syndrome (add (desired ts) e)=zero _ := by
    rw [Plan.syndrome_add,ok]
    funext i; simp [add,zero]
  funext i
  simp only [errors,outcomes_eval,ParityBasis.recover_correct _ _ valid,add]
  cases desired ts i <;> cases e i <;> rfl

theorem optimize_le (ts : Terms n) (x : ParityBasis.Word n) :
    loss (weights ts) (errors ts (optimize ts)) ≤ loss (weights ts) (errors ts x) := by
  let P := compile (supports ts)
  let want := desired ts
  obtain ⟨r,hit⟩ := ParityMinimum.complete P.columns (weights ts) (P.syndrome want)
    want (column_syndrome P want)
  obtain ⟨ok,eq⟩ := ParityMinimum.sound P.columns (weights ts) (P.syndrome want) r hit
  have feasible := (column_syndrome P r.read).symm.trans ok
  have le := ParityMinimum.optimal P.columns (weights ts) (P.syndrome want) r hit
    (errors ts x) (errors_feasible ts x)
  have picked : optimize ts=P.recover (add want r.read) := by
    unfold optimize optimizeVector
    dsimp only
    rw [Plan.withInputs_eq]
    change (match ParityMinimum.decode P.columns (weights ts) (P.syndrome want) with
      | some r=>P.recoverVector (add want r.read) | none=>Vector.replicate n false).get=_
    rw [hit]
    rfl
  rw [picked,realize_error ts r.read feasible]
  rw [eq] at le
  exact le

def minimizerVector (F : Formula n) : Vector Bool n := optimizeVector (moving (ClauseWalsh.table F))

def minimizer (F : Formula n) : ParityBasis.Word n := (minimizerVector F).get

theorem minimum (F : Formula n) (x : ParityBasis.Word n) :
    EqualityChainCut.violations F (minimizer F)≤EqualityChainCut.violations F x := by
  have h := optimize_le (moving (ClauseWalsh.table F)) x
  have z : ClauseWalsh.scale F*(EqualityChainCut.violations F (minimizer F):ℤ)≤
      ClauseWalsh.scale F*(EqualityChainCut.violations F x:ℤ) := by
    simp only [ClauseParityEnergy.scaled_cost]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr h) (by decide)) _
  exact Int.ofNat_le.mp (le_of_mul_le_mul_left z (ClauseWalsh.scale_pos F))

def decision (F : Formula n) : Bool :=
  let x := minimizerVector F
  F.eval x.get

theorem decision_correct (F : Formula n) : decision F=true ↔ ∃ x,F.eval x=true := by
  refine ⟨fun h=>⟨_,h⟩,?_⟩
  rintro ⟨x,h⟩
  apply (EqualityChainCut.zero_violations F (minimizer F)).mp
  exact Nat.eq_zero_of_le_zero ((minimum F x).trans_eq ((EqualityChainCut.zero_violations F x).mpr h))

theorem improving_flip (F : Formula n) (sat : ∃ x,F.eval x=true) :
    IsingImprovement.weight F (EqualityChainCut.candidate F (minimizer F)) = -2 := by
  rw [EqualityChainCut.candidate_weight,
    (EqualityChainCut.zero_violations F (minimizer F)).mpr ((decision_correct F).mpr sat)]
  decide

end PhysicalPnp.ClauseParitySearch
