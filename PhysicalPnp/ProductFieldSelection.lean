import PhysicalPnp.ProductFieldVerifier
import PhysicalPnp.ClauseQuadraticSolver
import PhysicalPnp.ClauseSpectralControls

/-! A preparation can extract a model even when its preferred bit string
fails. A global minimum-cut rule makes the preparation complete on the
semantic submodular quadratic class. -/

namespace PhysicalPnp.ProductFieldSelection

open LocalReferenceSpin (Formula)
open ClauseProductMean (mean decode)
open ProductFieldGibbs (prepare)

def attempt (F : Formula n) (w : Fin n→Bool) : Option (Vector Bool n) :=
  let p := prepare F w
  if mean F p < 1 then some (ClauseProductMean.witness F p) else none

theorem hit (F : Formula n) (w : Fin n→Bool) :
    (attempt F w).isSome=true ↔ mean F (prepare F w)<1 := by
  by_cases h : mean F (prepare F w)<1 <;> simp [attempt,h]

theorem found (F : Formula n) (w : Fin n→Bool) (v : Vector Bool n) (h : attempt F w=some v) :
    F.eval (fun i=>v[i.val])=true ∧
      IsingImprovement.weight F (EqualityChainCut.candidate F (fun i=>v[i.val])) = -2 := by
  by_cases small : mean F (prepare F w)<1
  · have same : ClauseProductMean.witness F (prepare F w)=v := by simpa [attempt,small] using h
    subst v
    have valid := ProductFieldGibbs.valid (1/2) (by norm_num) (ProductFieldGibbs.taps F) w
    exact ⟨ClauseProductMean.decode_model F _ valid small,ClauseProductMean.decode_cut F _ valid small⟩
  · simp [attempt,small] at h

def fromFlow (F : Formula n) := attempt F (ClauseQuadratic.minimum F)

theorem flow_complete (F : Formula n) (prom : ClauseQuadratic.IsSubmodularQuadratic F) :
    (fromFlow F).isSome=true ↔ ∃ a,F.eval a=true := by
  rw [fromFlow,hit]
  constructor
  · intro small
    exact ⟨_,ClauseProductMean.decode_model F _ (ProductFieldGibbs.valid _ (by norm_num) _ _) small⟩
  · intro yes
    have satisfying := (ClauseQuadratic.decide_complete F prom).mpr yes
    have margin := (ProductFieldGibbs.ready F _ satisfying).1
    linarith

private theorem missed_mean (e : ℚ) :
    mean BinaryFormulaImprovement.missed (fun _=>e)=(1-e)^3+2*e := by
  simp only [mean,BinaryFormulaImprovement.missed,List.map_cons,List.sum_cons,List.map_nil,
    List.sum_nil,add_zero,ClauseProductMean.unit]
  rw [ClauseProductMean.clause_distinct _ _ (by decide)]
  simp [ClauseProductMean.bitMass]
  ring

private theorem unique (v : Vector Bool 3) (sat : BinaryFormulaImprovement.missed.eval (fun i=>v[i.val])=true) :
    v = #v[false,false,true] := by
  have bits : v[0]=false ∧ v[1]=false ∧ v[2]=true := by
    cases x : v[0] <;> cases y : v[1] <;> cases z : v[2] <;>
      simp_all [BinaryFormulaImprovement.missed,Std.Sat.CNF.eval,Std.Sat.CNF.Clause.eval]
  apply Vector.ext
  intro k hk
  interval_cases k <;> simp_all

/-- One source center, chosen independent of this formula, fails as a
candidate yet its thermal neighborhood supplies the previous missed model. -/
theorem failed_center : let F := BinaryFormulaImprovement.missed
    F.eval (fun _=>false)=false ∧ mean F (fun _=>1/2)=9/8 ∧
    mean F (prepare F (fun _=>false))=4674/4913 ∧
    attempt F (fun _=>false)=some #v[false,false,true] := by
  let F := BinaryFormulaImprovement.missed
  have same : prepare F (fun _=>false) = fun _ => (1/17:ℚ) := by
    have depth : ProductFieldGibbs.taps F=4 := by
      change Nat.log2 (2^2)+2=4
      rw [Nat.log2_two_pow]
    funext i
    norm_num [prepare,ProductFieldGibbs.fields,depth]
  have score : mean F (prepare F (fun _=>false))=4674/4913 := by rw [same,missed_mean]; norm_num
  refine ⟨by decide,by rw [missed_mean]; norm_num,score,?_⟩
  change attempt F _=_
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp ((hit F _).mpr (by rw [score]; norm_num))
  exact h.trans (congrArg some (unique v (found F _ v h).1))

end PhysicalPnp.ProductFieldSelection
