import PhysicalPnp.ClausePairFlat

/-! The computation on a pair-flat formula emits no equality records.
Its representative vector is the identity and its actual checked output
is exactly the all-false assignment when that assignment satisfies the CNF. -/
namespace PhysicalPnp.ClausePairFlat

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Bits)
open ClauseLocalBlocks (scope groups)
open ClauseImplicationTernaryCover (repair)
open ClauseEqualityQuotient (compile)
open ParityBasis (zero)

private theorem zero_read (n : ℕ) : (Vector.replicate n false).get=zero n := by
  funext i; simp [Vector.get,zero]

private theorem read_injective : Function.Injective (Vector.get (n:=n) (α:=Bool)) := by
  intro x y h
  apply Vector.ext
  intro i hi
  exact congrFun h ⟨i,hi⟩

private theorem unlabelled (n : ℕ) : (compile ([] : List (Fin n × Fin n))).get=id := by
  funext i; simp [compile,Vector.get]

private theorem restore_empty (x : Vector Bool n) :
    (ClauseEqualityQuotient.restoreReport (compile []) x).value=x := by
  apply Vector.ext
  intro i hi
  simp [ClauseEqualityQuotient.restoreReport,compile,ClauseEqualityQuotient.read]

theorem affine_verdict (F : Formula n) (distinct : (F.map scope).Nodup) (width : Three F) (k : ℕ) :
    ClauseLocalAffine.solve ((ClauseAffineFilter.refineBlocks^[k]) (groups F))=
      if F.eval (zero n) then some (zero n) else none := by
  have narrow : ClauseLocalBlocks.Narrow F := fun c hc=>(width c hc).le
  have checked : ClauseLocalAffine.validates (groups F) (zero n)=F.eval (zero n) := Bool.eq_iff_iff.mpr
    ((ClauseLocalAffine.validates_iff ..).trans (ClauseLocalBlocks.exact F narrow _))
  rw [ClauseAffineFixedPoint.verdict _ (unrestricted F distinct width) k,checked]

private theorem vector_verdict (F : Formula n) (distinct : (F.map scope).Nodup) (width : Three F) :
    (ClauseLocalAffineWork.report (groups F)).value=
      if F.eval (zero n) then some (Vector.replicate n false) else none := by
  apply (Option.map_inj_right read_injective).mp
  have calc_ := affine_verdict F distinct width 0
  simp only [Function.iterate_zero_apply] at calc_
  rw [ClauseLocalAffineWork.solver_value,calc_]
  cases F.eval (zero n) <;> simp [zero_read]

/-- Exact output of the executable projected-implication contraction,
Gaussian solve, vector restoration and original-file check. -/
theorem verdict (F : Formula n) (distinct : (F.map scope).Nodup) (width : Three F) :
    repair F=if F.eval (zero n) then some (Vector.replicate n false) else none := by
  have narrow : ClauseLocalBlocks.Narrow F := fun c hc=>(width c hc).le
  simp only [repair,no_cycles F distinct width,unlabelled,CNF.relabel_id,ClauseRenamedRepair.run,
    ClauseLocalBlocks.organizeAs_value,(ClauseLocalBlocks.fits_iff F).mpr narrow,if_true,
    ClauseRenamedRepair.finish,vector_verdict F distinct width]
  have lifted : ClauseRenamedRepair.lift (compile []) (Vector.replicate n false)=Vector.replicate n false :=
    restore_empty _
  cases ok : F.eval (zero n) <;> simp [restore_empty,lifted,(ClauseRepairRawWork.check_spec F _).1,zero_read,ok]

theorem proper_verdict (F : Formula n) (distinct : (F.map scope).Nodup)
    (proper : ∀c∈F,(c.map Prod.fst).Nodup ∧ c.length=3) :
    repair F=if F.eval (zero n) then some (Vector.replicate n false) else none :=
  verdict F distinct (three_of_proper F proper)

end PhysicalPnp.ClausePairFlat
