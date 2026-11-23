import PhysicalPnp.ClauseRepairRawWork
import PhysicalPnp.ClauseEqualityQuotientWork

/-! Group clauses after merging equal public names. Lift the candidate to
all original sites in an eager vector, then check the original clauses. -/

namespace PhysicalPnp.ClauseRenamedRepair

open ClauseLocalAffine (Bits Block)
open ClauseLocalBlocks (fits groups Narrow ByScopeAffine organizeAs)
open ClauseEnergyPolynomial (Meter)
open LocalReferenceSpin (Formula)

def lift (r : Vector (Fin n) n) (x : Vector Bool n) := (ClauseEqualityQuotient.restoreReport r x).value

@[simp] private theorem restore_value (r : Vector (Fin n) n) (x : Vector Bool n) :
    (ClauseEqualityQuotient.restoreReport r x).value=lift r x := rfl

theorem lift_get (r : Vector (Fin n) n) (x : Vector Bool n) : (lift r x).get=x.get∘r.get := by
  funext i; simp [lift,ClauseEqualityQuotient.restoreReport,ClauseEqualityQuotient.read,Vector.get]

def finish (F : Formula n) (r : Vector (Fin n) n) (bs : List (Block n)) : Meter (Option (Vector Bool n)) :=
  let solve := ClauseLocalAffineWork.report bs
  match solve.value with
  | none => ⟨none,solve.work+1⟩
  | some x =>
    let restored := ClauseEqualityQuotient.restoreReport r x
    let y := restored.value
    let verify := ClauseRepairRawWork.check y.get F
    ⟨if verify.value then some y else none,solve.work+verify.work+restored.work+1⟩

def run (F : Formula n) (r : Vector (Fin n) n) (G : Formula n) : Meter (Option (Vector Bool n)) :=
  let tables := organizeAs G some none
  match tables.value with
  | none => ⟨none,tables.work+1⟩
  | some bs =>
    let result := finish F r bs
    ⟨result.value,tables.work+result.work+1⟩

theorem sound (F : Formula n) (r : Vector (Fin n) n) (G : Formula n) (y : Vector Bool n)
    (hit : (run F r G).value=some y) : F.eval y.get=true := by
  cases h : fits G <;> simp [run,ClauseLocalBlocks.organizeAs_value,h] at hit
  cases found : (ClauseLocalAffineWork.report (groups G)).value with
  | none => simp [finish,found] at hit
  | some x =>
    cases ok : F.eval (lift r x).get <;> simp [finish,found,(ClauseRepairRawWork.check_spec ..).1,ok] at hit
    exact hit ▸ ok

theorem complete (F : Formula n) (r : Vector (Fin n) n) (G : Formula n) (identified : G=F.relabel r.get)
    (small : Narrow G) (closed : ByScopeAffine G) (x : Bits n) (pass : G.eval x=true) :
    ∃y,(run F r G).value=some y := by
  obtain ⟨a,found⟩ := ClauseLocalAffine.complete_affine _ (ClauseLocalBlocks.groups_affine G closed) x
    ((ClauseLocalBlocks.exact G small x).mpr pass)
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp ((ClauseLocalAffineWork.solver_value _).trans found)
  have valid := (ClauseLocalBlocks.exact G small _).mp (ClauseLocalAffine.sound _ _ found)
  have checked : F.eval (lift r v).get=true := by
    rw [lift_get,←Std.Sat.CNF.eval_relabel,←identified]
    exact valid
  exact ⟨lift r v,by simp [run,ClauseLocalBlocks.organizeAs_value,(ClauseLocalBlocks.fits_iff G).mpr small,
    finish,hv,(ClauseRepairRawWork.check_spec ..).1,checked]⟩

theorem finish_work (F : Formula n) (r : Vector (Fin n) n) (bs : List (Block n)) :
    (finish F r bs).work≤ClauseLocalAffineWork.solverBound n bs.length+2*LocalCNF.records F+4*n+3 := by
  have solver := ClauseLocalAffineWork.solver_work bs
  cases found : (ClauseLocalAffineWork.report bs).value with
  | none => simp only [finish,found]; omega
  | some v =>
    have check := (ClauseRepairRawWork.check_spec F (lift r v).get).2
    simp only [finish,found,restore_value,ClauseEqualityQuotient.restore_work]; omega

def workBound (L : ℕ) := 230*(L+1)^2+ClauseLocalAffineWork.solverBound L L+6*L+4

theorem run_work (F : Formula n) (r : Vector (Fin n) n) (G : Formula n) (L : ℕ)
    (sites : n≤L) (rows : G.length≤L) (occ : ClauseLocalBlocks.literals G≤L) (records : LocalCNF.records F≤L) :
    (run F r G).work≤workBound L := by
  have tables := ClauseLocalBlocks.organizeAs_work G some none L rows occ
  have blocks := (ClauseLocalBlocks.group_count G).trans rows
  have amount := ClauseLocalAffineWork.solver_mono sites blocks
  have calculation := finish_work F r (groups G)
  cases h : fits G <;> simp only [run,ClauseLocalBlocks.organizeAs_value,h,Bool.false_eq_true,if_false,if_true,workBound] <;> omega

end PhysicalPnp.ClauseRenamedRepair
