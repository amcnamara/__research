import PhysicalPnp.ClauseOverlapCube
import PhysicalPnp.ClauseRepairRaw
import PhysicalPnp.ClauseLocalBlocksNumeric

/-! Both original-file search methods find the unique 010 assignment in
the modified cube and return no witness in the full cube. -/

namespace PhysicalPnp.ClauseRepairCube

open ClauseOverlapCube (formula word row)
open ClauseLocalBlocks (scope fiber ByScopeAffine Narrow)

private theorem full_names (spare : Bool) : ∀c∈formula spare,scope c=Finset.univ := by
  intro c hc
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hc
  ext i
  simp [scope,ClauseOverlapCube.clause,List.map_ofFn]
  fin_cases i <;> simp

theorem affine (spare : Bool) : ByScopeAffine (formula spare) := by
  intro s
  by_cases same : s=Finset.univ
  · have all : fiber (formula spare) s=formula spare :=
      List.filter_eq_self.mpr (fun c h=>decide_eq_true ((full_names spare c h).trans same.symm))
    rw [all]
    intro x y z hx hy hz
    obtain ⟨flag,rfl⟩ := (ClauseOverlapCube.unique spare x).mp hx
    obtain ⟨_,rfl⟩ := (ClauseOverlapCube.unique spare y).mp hy
    obtain ⟨_,rfl⟩ := (ClauseOverlapCube.unique spare z).mp hz
    apply (ClauseOverlapCube.unique spare _).mpr
    exact ⟨flag,by funext i; cases h : row 2 i <;> simp [ClauseLocalAffine.xor3,h]⟩
  · have empty : fiber (formula spare) s=[] := List.filter_eq_nil_iff.mpr (fun c h=>by
      simp [full_names spare c h,Ne.symm same])
    rw [empty]
    intro _ _ _ _ _ _
    rfl

theorem raw (method : ClauseRepairRaw.Method) (spare : Bool) :
    (ClauseRepairRaw.search method (word spare)).isSome=spare := by
  let F := formula spare
  let p := SpectralRawFormula.pack (F.relabel Fin.valEmbedding)
  have parsed : SpectralRawFormula.parse (word spare)=some p := by
    simp [SpectralRawFormula.parse,word,HistoryCNF.parse_serialize,p,F]
  have width : Narrow F := by
    intro c hc; rw [full_names spare c hc]; decide
  have pp := ClauseLocalBlocks.packed_promises (F.relabel Fin.valEmbedding)
  have small := pp.1.mpr ((ClauseLocalBlocks.small_rename Fin.valEmbedding F).mpr width)
  have closed := pp.2.mpr ((ClauseLocalBlocks.affine_rename Fin.valEmbedding F).mpr (affine spare))
  exact Bool.eq_iff_iff.mpr ((ClauseRepairRaw.on_affine method _ p parsed small closed).trans (ClauseOverlapCube.raw spare))

end PhysicalPnp.ClauseRepairCube
