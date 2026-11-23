import PhysicalPnp.ClauseOverlapLadderAffine
import PhysicalPnp.ClauseOverlapLadderCensus

/-! Repeat one ordinary clause from each left edge. The satisfying rows of
every scope stay the same. Counts for the full syndrome bank can be derived
from the actual compiled dimensions without allocating the bank. -/

namespace PhysicalPnp.ClauseOverlapWeights

open ClauseOverlapLadder (edge formula)
open ClauseLocalAffine (Bits)
open ClauseLocalBlocks (fiber ByScopeAffine Narrow)

def extra (a : Bits b) := (List.finRange b).map (fun i=>(edge false i (a i)).row false false)
def weighted (a d : Bits b) := formula a d ++ extra a

theorem existing (a d : Bits b) {c} (mem : c∈extra a) : c∈formula a d := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  apply List.mem_flatMap.mpr
  refine ⟨edge false i (a i),List.mem_append_left _ ?_,List.mem_cons_self⟩
  apply List.mem_cons_of_mem
  exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

private theorem same_eval (F G : LocalReferenceSpin.Formula n) (same : ∀c,c∈F ↔ c∈G)
    (x : Bits n) : F.eval x=G.eval x := by
  apply Bool.eq_iff_iff.mpr
  simp only [Std.Sat.CNF.eval,List.all_eq_true]
  exact ⟨fun h c m=>h c ((same c).mpr m),fun h c m=>h c ((same c).mp m)⟩

theorem contents (a d : Bits b) {c} : c∈weighted a d ↔ c∈formula a d :=
  List.mem_append.trans ⟨fun h=>h.elim id (fun m=>existing a d m),Or.inl⟩

theorem witness_iff (a d : Bits b) (x : Bits (ClauseOverlapLadder.count b)) :
    (weighted a d).eval x=(formula a d).eval x := same_eval _ _ (fun _=>contents a d) x

theorem source_affine (a d : Bits b) : ByScopeAffine (weighted a d) := by
  intro s
  have agree := fun x=>same_eval (fiber (weighted a d) s) (fiber (formula a d) s)
    (fun c=>by simp only [fiber,List.mem_filter,contents]) x
  exact (funext agree).symm ▸ ClauseOverlapLadder.by_scope_affine a d s

theorem source_narrow (a d : Bits b) : Narrow (weighted a d) :=
  fun c m=>ClauseOverlapLadder.narrow a d c ((contents a d).mp m)

theorem size (a d : Bits b) : (weighted a d).length=9*b+16 := by
  simp [weighted,extra,ClauseOverlapLadder.clause_count]
  omega

structure Dimensions where
  bits : ℕ
  movingTerms : ℕ
  rank : ℕ
  checks : ℕ
  deriving Repr, BEq

def dimensions (a d : Bits b) : Option Dimensions := do
  let w := HistoryCNF.serialize (weighted a d)
  let p ← SpectralRawFormula.parse w
  let rows := ClauseParityEnergy.supports (ClauseParityEnergy.moving (ClauseWalsh.table p.formula))
  let plan := ParityBasis.Dense.report rows
  return ⟨w.length,rows.length,plan.plan.rank,plan.plan.checks⟩

end PhysicalPnp.ClauseOverlapWeights
