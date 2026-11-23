import PhysicalPnp.ClauseParitySearch
import PhysicalPnp.ParityMinimumBudget

/-! Nonnegative violation counts supply a public threshold. A solver may
enumerate affordable errors directly, even if there are many check bits. -/

namespace PhysicalPnp.ClauseParityBudget

open LocalReferenceSpin (Formula)
open ClauseParityEnergy (moving baseline loss errors desired weights supports)
open ClauseWalsh (table)
open ParityBasis (compile add)

def budget (F : Formula n) : ℕ := (-(baseline (table F))).toNat/2

theorem model_iff (F : Formula n) (x : Fin n→Bool) :
    F.eval x=true ↔ baseline (table F)≤0 ∧
      loss (weights (moving (table F))) (errors (moving (table F)) x)≤budget F := by
  have threshold (b : ℤ) (c : ℕ) : b+2*(c:ℤ)≤0 ↔ b≤0 ∧ c≤(-b).toNat/2 := by omega
  rw [budget,←threshold,←ClauseParityEnergy.scaled_cost,←EqualityChainCut.zero_violations]
  constructor
  · intro zero; simp [zero]
  · intro h
    by_contra nz
    exact (not_lt_of_ge h) (mul_pos (ClauseWalsh.scale_pos F) (Int.natCast_pos.mpr (Nat.pos_of_ne_zero nz)))

def witnessVector (F : Formula n) : Option (Vector Bool n) :=
  let tab := table F
  if baseline tab≤0 then
    let ts := moving tab
    let P := compile (supports ts)
    let want := desired ts
    (P.withInputs want (fun cols target=>ParityMinimumBudget.search cols (weights ts) target
      ((-baseline tab).toNat/2))).map (fun r=>P.recoverVector (add want r.read))
  else none

def witness (F : Formula n) : Option (Fin n→Bool) := (witnessVector F).map Vector.get

private theorem witness_eq (F : Formula n) :
    witness F =
      let tab := table F
      if baseline tab≤0 then
        let ts := moving tab
        let P := compile (supports ts)
        let want := desired ts
        (ParityMinimumBudget.search P.columns (weights ts) (P.syndrome want)
          (budget F)).map (fun r=>P.recover (add want r.read))
      else none := by
  unfold witness witnessVector budget
  dsimp only
  split <;> simp [ParityBasis.Plan.withInputs_eq,Option.map_map,Function.comp_def,ParityBasis.Plan.recover]
  rfl

theorem sound (F : Formula n) (x : Fin n→Bool) (hit : witness F=some x) : F.eval x=true := by
  let ts := moving (table F)
  let P := compile (supports ts)
  let want := desired ts
  by_cases hb : baseline (table F)≤0
  · simp only [witness_eq,if_pos hb,Option.map_eq_some_iff] at hit
    obtain ⟨r,found,rfl⟩ := hit
    obtain ⟨valid,price,small⟩ := ParityMinimumBudget.sound P.columns (weights ts) (P.syndrome want)
      (budget F) r found
    have ok := (ClauseParitySearch.column_syndrome P r.read).symm.trans valid
    apply (model_iff F _).2
    refine ⟨hb,?_⟩
    rw [ClauseParitySearch.realize_error ts r.read ok]
    rw [price] at small
    exact small
  · simp [witness_eq,hb] at hit

theorem complete (F : Formula n) (x : Fin n→Bool) (sat : F.eval x=true) :
    ∃ y,witness F=some y := by
  let ts := moving (table F)
  let P := compile (supports ts)
  let want := desired ts
  obtain ⟨hb,small⟩ := (model_iff F x).1 sat
  obtain ⟨r,hit⟩ := ParityMinimumBudget.complete P.columns (weights ts) (P.syndrome want)
    (budget F) (ClauseParityEnergy.weight_pos F) (errors ts x) (ClauseParitySearch.errors_feasible ts x) small
  refine ⟨P.recover (add want r.read),?_⟩
  simp only [witness_eq,if_pos hb]
  change (ParityMinimumBudget.search P.columns (weights ts) (P.syndrome want) (budget F)).map _=_
  rw [hit]
  rfl

theorem decision (F : Formula n) : (witness F).isSome=ClauseParitySearch.decision F := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isSome_iff_exists,ClauseParitySearch.decision_correct]
  exact ⟨fun ⟨x,h⟩=>⟨x,sound F x h⟩,fun ⟨x,h⟩=>complete F x h⟩

end PhysicalPnp.ClauseParityBudget
