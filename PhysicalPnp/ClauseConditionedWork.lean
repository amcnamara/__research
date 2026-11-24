import PhysicalPnp.ClauseConditionedSolve
import PhysicalPnp.ClauseFrontierForestRawWork

/-! An eager count pass for each signed coordinate. Each pass obtains one total
for its affine region and one singleton failure count for every residual row. -/
namespace PhysicalPnp.ClauseConditioned.Work

open Std.Sat (CNF)
open ClauseLocalAffine (Equation)
open ClauseFrontierAffine (Data)
open ClauseFrontierFlatCount (Lit pinned contrary failureCount affineCount failureReport)
open ClauseFrontierForest.Work (Job queryCost)
open private batch batch_value batch_bound query_work from PhysicalPnp.ClauseFrontierForestWork

private def single (es : List (Equation n)) (c : CNF.Clause (Fin n)) : Job ℕ :=
  let fit := failureReport es [c]
  ⟨fit.value,fit.fits,fit.work⟩

private def flag (es : List (Equation n)) (cs : CNF (Fin n)) (l : Lit n) : Job Bool :=
  let side := pinned es [contrary l]
  let cap := failureReport side []
  let counts := batch (single side) cs
  ⟨counts.value.any (·==cap.value),counts.fits+cap.fits,
    counts.work+cap.work+cs.length*(n+3)+2*es.length+8⟩

private theorem flag_value (es : List (Equation n)) (cs : CNF (Fin n)) (l : Lit n) :
    (flag es cs l).value=blocked es cs l := by
  have empty (side : List (Equation n)) : (failureReport side []).value=affineCount side := by
    rw [(ClauseFrontierFlatCount.failure_report ..).1]
    simp [failureCount,pinned,ClauseFrontierFlatCount.failedPins]
  simp only [flag,blocked,batch_value,List.any_map,Function.comp_def,single,empty,
    (ClauseFrontierFlatCount.failure_report ..).1]

def flagCost (n e m w : ℕ) := (m+1)*(queryCost n (e+1) w 1+n+7)+2*e+10

private theorem flag_work (es : List (Equation n)) (cs : CNF (Fin n)) (l : Lit n) (w : ℕ)
    (width : ∀ c∈cs,c.length≤w) :
    (flag es cs l).fits≤cs.length+1 ∧ (flag es cs l).work≤flagCost n es.length cs.length w := by
  let side := pinned es [contrary l]
  let Q := queryCost n side.length w 1
  have size : side.length=es.length+1 := by simp [side,pinned]
  have each (c) (mem : c∈cs) : (single side c).fits≤1 ∧ (single side c).work≤Q :=
    ⟨(ClauseFrontierFlatCount.failure_report side [c]).2.1.le,
      query_work side [c] w 1 (by simp) (by simpa using width c mem)⟩
  obtain ⟨fits,bound⟩ := batch_bound (single side) cs 1 Q each
  have extra : (failureReport side []).work≤Q := query_work side [] w 1 (by simp) (by simp)
  have nfit := (ClauseFrontierFlatCount.failure_report side []).2.1
  change (batch (single side) cs).fits+(failureReport side []).fits≤_ ∧
    (batch (single side) cs).work+(failureReport side []).work+cs.length*(n+3)+2*es.length+8≤_
  refine ⟨by simpa [nfit] using Nat.add_le_add_right fits 1,?_⟩
  unfold flagCost
  rw [←size]
  change _ ≤ (cs.length+1)*(Q+n+7)+2*es.length+10
  nlinarith only [bound,extra,Nat.zero_le n,Nat.zero_le cs.length]

private def collect (es : List (Equation n)) (cs : CNF (Fin n)) : List (Lit n)→Job (List (Lit n))
  | [] => ⟨[],0,1⟩
  | l::ls =>
    let v := flag es cs l
    let rest := collect es cs ls
    ⟨if v.value then l::rest.value else rest.value,v.fits+rest.fits,v.work+rest.work+3⟩

private theorem collect_value (es : List (Equation n)) (cs : CNF (Fin n)) (ls : List (Lit n)) :
    (collect es cs ls).value=ls.filter (blocked es cs) := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp [collect,flag_value,ih,List.filter_cons]

private theorem collect_work (es : List (Equation n)) (cs : CNF (Fin n)) (ls : List (Lit n)) (w : ℕ)
    (width : ∀ c∈cs,c.length≤w) :
    (collect es cs ls).fits≤ls.length*(cs.length+1) ∧
      (collect es cs ls).work≤1+ls.length*(flagCost n es.length cs.length w+3) := by
  induction ls with
  | nil => simp [collect]
  | cons l ls ih =>
    obtain ⟨f,c⟩ := flag_work es cs l w width
    obtain ⟨g,v⟩ := ih
    simp only [collect,List.length_cons,Nat.succ_mul]
    omega

def fit (F : CNF (Fin n)) (es : List (Equation n)) (cs : CNF (Fin n)) : Job (Option (Data n)) :=
  let ls := collect es cs (signed n)
  let v := ClauseLocalAffineWork.candidateReport (pinned es ls.value)
  ⟨v.value.filter (fun u=>F.eval u.get),ls.fits+1,
    ls.work+v.work+2*LocalCNF.records F+3*es.length+12*n+10⟩

theorem fit_value (F : CNF (Fin n)) (es : List (Equation n)) (cs : CNF (Fin n)) :
    (fit F es cs).value=check F es cs := by
  simp [fit,collect_value,check,ClauseFrontierAffine.gaussian,forced]

def fitCost (n m e w R : ℕ) :=
  1+2*n*(flagCost n e m w+3)+ClauseLocalAffineWork.gaussianBound n (e+2*n)+2*R+3*e+12*n+10

theorem fit_work (F : CNF (Fin n)) (es : List (Equation n)) (cs : CNF (Fin n)) (w : ℕ)
    (width : ∀ c∈cs,c.length≤w) :
    (fit F es cs).fits≤2*n*(cs.length+1)+1 ∧
      (fit F es cs).work≤fitCost n cs.length es.length w (LocalCNF.records F) := by
  let ls := collect es cs (signed n)
  have length : ls.value.length≤2*n := by
    rw [show ls.value=(signed n).filter (blocked es cs) from collect_value ..,←signed_length n]
    exact List.length_filter_le ..
  have e : (pinned es ls.value).length≤es.length+2*n := by simpa [pinned] using Nat.add_le_add_left length es.length
  have gauss := (ClauseLocalAffineWork.gaussian_work (pinned es ls.value)).trans (ClauseLocalAffineWork.gaussian_mono n e)
  obtain ⟨f,c⟩ := collect_work es cs (signed n) w width
  rw [signed_length] at f c
  change ls.fits+1≤_ ∧ ls.work+(ClauseLocalAffineWork.candidateReport (pinned es ls.value)).work+_+_+_+_≤_
  dsimp only [ls] at *
  unfold fitCost
  omega

end PhysicalPnp.ClauseConditioned.Work
