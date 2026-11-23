import PhysicalPnp.ClauseImplicationTrianglesPins

/-! A four-edge implication cycle still fixes all its variables to one value.
With only triangle tests, it emits no equations. This checks where the new
row projection can still miss a satisfiable CNF with four named variables. -/
namespace PhysicalPnp.ClauseImplicationTriangles

open ClauseLocalAffine (Bits Block Satisfies)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (groups Narrow)
open private extension from PhysicalPnp.ClauseAffineFixedPoint

theorem survivors_of_no_links (F : Formula n) (empty : linked F=[]) : survivors F=groups F := by
  have es : equations F=[] := by simp [equations,empty]
  have unchanged (B : Block n) : ClauseAffineFilter.keep B (ClauseAffineFilter.extendible [] B)=B := by
    have every (y : Bits B.address.length) : ClauseAffineFilter.extendible [] B y=true := by
      obtain ⟨x,hx⟩ := extension B y
      exact (ClauseAffineFilter.extendible_iff ..).mpr ⟨x,by simp [Satisfies],hx⟩
    simp [ClauseAffineFilter.keep,every,ClauseAffineFixedPoint.table_eta]
  simp [survivors,es,ClauseAffineFilter.run_value,ClauseAffineFilter.screen,ClauseAffineFilter.mask,unchanged]

def squareOr : Formula 4 :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,true)],[(1,false),(2,true)],
   [(2,false),(3,true)],[(3,false),(0,true)]]

theorem squareOr_models (x : Bits 4) : squareOr.eval x=true ↔ x=fun _=>true := by
  revert x; decide

theorem square_no_triangles : linked squareOr=[] := by decide +kernel

theorem square_missed : pinSearch squareOr=none ∧ squareOr.eval (fun _=>true)=true := by
  have isolated : (squareOr.map ClauseLocalBlocks.scope).Nodup := by decide +kernel
  have proper : ∀ c∈squareOr,(c.map Prod.fst).Nodup ∧ 2≤c.length := by decide +kernel
  have narrow : Narrow squareOr := (ClauseLocalBlocks.fits_iff _).mp (by decide +kernel)
  have fail : ClauseLocalAffine.validates (groups squareOr) (ParityBasis.zero _)=false := by
    apply Bool.eq_false_iff.mpr
    intro good
    have ok := (ClauseLocalBlocks.exact _ narrow _).mp ((ClauseLocalAffine.validates_iff ..).mp good)
    exact Bool.noConfusion ((show squareOr.eval (ParityBasis.zero _)=false by decide).symm.trans ok)
  have before := ClauseAffineFixedPoint.verdict _ (ClauseAffineScopeLimit.unrestricted _ isolated proper) 0
  simp only [Function.iterate_zero_apply,fail] at before
  simp [pinSearch,survivors_of_no_links squareOr square_no_triangles,before,(squareOr_models _).mpr rfl]

end PhysicalPnp.ClauseImplicationTriangles
