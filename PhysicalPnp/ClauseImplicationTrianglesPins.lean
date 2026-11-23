import PhysicalPnp.ClauseImplicationTriangles
import PhysicalPnp.ClauseAffineFilterControl
import PhysicalPnp.ClauseAffineScopeLimit

/-! Intersect each shared-variable truth table with the extendible rows of
the publicly detected triangle equations. On the example below all its
scopes are distinct and every initial affine hull is unrestricted. One
triangle-seeded round and one Gaussian candidate recover its unique model. -/
namespace PhysicalPnp.ClauseImplicationTriangles

open ClauseLocalAffine (Bits Block Pass)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (groups Narrow)
open private for_kernel from PhysicalPnp.ClauseAffineFilterControl

def survivors (F : Formula n) : List (Block n) := (ClauseAffineFilter.run (equations F) (groups F)).value

theorem survivors_iff (F : Formula n) (narrow : Narrow F) (x : Bits n) :
    Pass (survivors F) x ↔ F.eval x=true := by
  rw [survivors,ClauseAffineFilter.run_value]
  have preserve := ClauseAffineFilter.preserves (groups F) (equations F)
    (fun a ha=>sound F a ((ClauseLocalBlocks.exact F narrow a).mp ha)) x
  exact preserve.trans (ClauseLocalBlocks.exact F narrow x)

/-- Validate the single resulting candidate against all the original clauses. -/
def pinSearch (F : Formula n) : Option (Bits n) :=
  (ClauseLocalAffine.solve (survivors F)).bind fun x=>if F.eval x then some x else none

theorem pin_sound (F : Formula n) (x : Bits n) (hit : pinSearch F=some x) : F.eval x=true := by
  obtain ⟨v,_,res⟩ := Option.bind_eq_some_iff.mp hit
  split at res
  · cases res; assumption
  · contradiction

theorem pin_complete (F : Formula n) (narrow : Narrow F) (affine : ∀B∈survivors F,B.Affine)
    (x : Bits n) (yes : F.eval x=true) : ∃y,pinSearch F=some y := by
  obtain ⟨y,hit⟩ := ClauseLocalAffine.complete_affine _ affine x ((survivors_iff F narrow x).mpr yes)
  have checked := (survivors_iff F narrow y).mp (ClauseLocalAffine.sound _ y hit)
  exact ⟨y,by simp [pinSearch,hit,checked]⟩

/-- The middle implication is written positive literal first. -/
def triangleOr : Formula 3 :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,true)],[(2,true),(1,false)],[(2,false),(0,true)]]

theorem triangleOr_models (x : Bits 3) : triangleOr.eval x=true ↔ x=fun _=>true := by
  revert x; decide

theorem ordinary_stalls (k : ℕ) :
    ClauseLocalAffine.solve ((ClauseAffineFilter.refineBlocks^[k]) (groups triangleOr))=none := by
  have scope : (triangleOr.map ClauseLocalBlocks.scope).Nodup := by decide +kernel
  have proper : ∀ c∈triangleOr,(c.map Prod.fst).Nodup ∧ 2≤c.length := by decide +kernel
  have narrow : Narrow triangleOr := (ClauseLocalBlocks.fits_iff _).mp (by decide +kernel)
  have fail : ClauseLocalAffine.validates (groups triangleOr) (ParityBasis.zero _)=false := by
    apply Bool.eq_false_iff.mpr
    intro good
    have ok := (ClauseLocalBlocks.exact _ narrow _).mp ((ClauseLocalAffine.validates_iff ..).mp good)
    exact Bool.noConfusion ((show triangleOr.eval (ParityBasis.zero _)=false by decide).symm.trans ok)
  rw [ClauseAffineFixedPoint.verdict _ (ClauseAffineScopeLimit.unrestricted _ scope proper) k,fail]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2500000 in
theorem pin_repaired : (pinSearch triangleOr).map List.ofFn=some [true,true,true] := by
  unfold pinSearch survivors
  rw [for_kernel]
  decide +kernel

end PhysicalPnp.ClauseImplicationTriangles
