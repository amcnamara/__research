import PhysicalPnp.ClauseFrontierForestWork
import PhysicalPnp.ClauseFrontierSetupRaw
import PhysicalPnp.TourSwitchSATMaskScan

/-! The raw forest reader reuses its classified clause scopes to retain
literal rows, emits an occurrence mask in the supplied spelling, and runs
the public verifier on that word and mask. -/
namespace PhysicalPnp.ClauseFrontierForest.RawWork

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed)
open LocalReferenceSpin (Formula)
open ClauseFrontierAffine (Scope Data constraints residual)
open ClauseLocalBlocks (label keys Tagged scope)
open ClauseFrontierSetup (seek seek_value uniqueScopes uniqueScopes_value classify classify_value)
open ClauseFrontierForest.Work (prepareReport lowerReport walkReport)
open private sizes from PhysicalPnp.ClauseFrontierSetupRaw
open private unique from PhysicalPnp.ClauseWalshTemplateCost

private def keepRows (ss : List (Scope n)) : List (Tagged n)→Meter (Formula n)
  | [] => ⟨[],1⟩
  | t::ts =>
    let hit := seek t.1 ss
    let later := keepRows ss ts
    ⟨if hit.value then later.value else t.2::later.value, later.work+hit.work+3⟩

private theorem keep_value (ss : List (Scope n)) (F : Formula n) :
    (keepRows ss (label F)).value=F.filter (fun c=>!(ss.contains (scope c))) := by
  induction F with
  | nil => rfl
  | cons c F ih => by_cases h:scope c∈ss <;>
      simp [keepRows,label,seek_value,List.contains_eq_mem,h] at ih ⊢ <;> exact ih

private theorem keep_work (ss : List (Scope n)) (ts : List (Tagged n)) :
    (keepRows ss ts).work≤(ClauseFrontierSetup.remaining ss ts).work := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (keepRows ss ts).work+(seek t.1 ss).work+3≤
      (ClauseFrontierSetup.remaining ss ts).work+(seek t.1 ss).work+3*t.2.length+3
    omega

/-- Keep the residual rows themselves for failure counts. This skips
the separate deduplication of exposed coordinates needed by affine search. -/
def input (F : Formula n) : Meter (List (ClauseLocalAffine.Equation n) × Formula n) :=
  let ts := ClauseLocalBlocks.labelMeter F
  let ks := uniqueScopes (ts.value.1.map Prod.fst)
  let table := classify ts.value.1 ks.value
  let rs := keepRows table.value.2 ts.value.1
  ⟨(table.value.1,rs.value),ts.work+3*ts.value.1.length+ks.work+table.work+rs.work+8⟩

theorem input_value (F : Formula n) : (input F).value=(constraints F,residual F) := by
  simp only [input,ClauseLocalBlocks.label_value,uniqueScopes_value]
  change ((classify (label F) (keys (label F))).value.1,
    (keepRows (classify (label F) (keys (label F))).value.2 (label F)).value)=_
  rw [classify_value,keep_value]
  rfl

theorem input_work (F : Formula n) : (input F).work≤ClauseFrontierSetup.allowance n (LocalCNF.records F) := by
  apply le_trans _ (ClauseFrontierSetup.prepare_work F)
  let ts := ClauseLocalBlocks.labelMeter F
  let ks := uniqueScopes (ts.value.1.map Prod.fst)
  let table := classify ts.value.1 ks.value
  let names := ClauseFrontierSetup.remaining table.value.2 ts.value.1
  let shared := ts.work+3*ts.value.1.length+ks.work+table.work
  change shared+(keepRows table.value.2 ts.value.1).work+8≤shared+names.work+(unique names.value).work+8
  have h : (keepRows table.value.2 ts.value.1).work≤names.work := keep_work ..
  omega

private def select (F : Formula n) (es : List (ClauseLocalAffine.Equation n)) (cs : Formula n) :
    Meter (Option (Data n)) :=
  let p := prepareReport es cs
  let estimate := lowerReport p.value es
  if 0<estimate.value then
    let child := walkReport p.value (List.finRange n) es
    ⟨child.value,p.work+estimate.work+child.work+4*n+7⟩
  else if p.value.certified then ⟨none,p.work+estimate.work+4⟩ else
    let backup := ClauseFrontierSetup.evaluate F
    ⟨backup.value.result,p.work+estimate.work+backup.work+5⟩

private theorem select_value (F : Formula n) : (select F (constraints F) (residual F)).value=solve F := by
  simp only [select,solve,plan,Work.prepare_value,Work.lower_value]
  split
  · exact Work.walk_value ..
  · split <;> simp_all [ClauseFrontierSetup.evaluate_value]

private theorem select_work (F : Formula n) (ok : (plan F).certified=true) :
    (select F (constraints F) (residual F)).work ≤
      (Work.certifiedReport (constraints F) (residual F)).work+1 := by
  have h : (prepareReport (constraints F) (residual F)).value.certified=true := by simpa [Work.prepare_value,plan] using ok
  simp only [select,Work.certifiedReport,h,if_true]
  split <;> dsimp only <;> omega

end PhysicalPnp.ClauseFrontierForest.RawWork
