import PhysicalPnp.ClauseLocalAffineBlock
import PhysicalPnp.ParityBasisCost

/-! Solve a list of required parity equations on the original n variables.
The right sides, residual check bits and returned assignment are materialized.
Back substitution sets the free data bits to false. -/
namespace PhysicalPnp.ClauseLocalAffine

open ParityBasis (Plan)

def Satisfies (es : List (Equation n)) (x : Bits n) := ∀e∈es,holds e x

def lhs (es : List (Equation n)) := es.map Prod.fst

def rhs (es : List (Equation n)) : Vector Bool (lhs es).length :=
  ⟨(es.map Prod.snd).toArray,by simp [lhs]⟩

theorem equations_iff (es : List (Equation n)) (x : Bits n) :
    Satisfies es x ↔ ParityBasis.evalRows (lhs es) x=(rhs es).get := by
  constructor
  · intro all; funext i
    let j : Fin es.length := ⟨i.val,by simpa [lhs] using i.isLt⟩
    have h := all (es.get j) (List.get_mem ..)
    rw [ParityBasis.evalRows_apply]
    change ClauseWalsh.parity ((es.map Prod.fst)[i.val]'(by simpa [lhs] using i.isLt)) x=_
    simpa [j,rhs,holds,Vector.get,List.get_eq_getElem] using h
  · intro eq e mem
    obtain ⟨i,lt,rfl⟩ := List.mem_iff_getElem.mp mem
    have h := congrFun eq (⟨i,by simpa [lhs] using lt⟩ : Fin (lhs es).length)
    simpa [ParityBasis.evalRows_apply,lhs,rhs,holds,Vector.get] using h

private theorem zero_vector (P : Plan n t) (y : Bits t) :
    P.syndromeVector y=Vector.replicate P.checks false ↔ P.syndrome y=ParityBasis.zero P.checks := by
  constructor
  · intro h
    rw [←P.read_syndromeVector,h]
    funext i; simp [ParityBasis.zero]
  · intro h
    apply Vector.ext
    intro i hi
    have e := congrFun ((P.read_syndromeVector y).trans h) ⟨i,hi⟩
    simpa [ParityBasis.zero] using e

def findPlan (P : Plan n t) (target : Vector Bool t) : Option (Bits n) :=
  let y := target.get
  if P.syndromeVector y=Vector.replicate P.checks false then
    let x := P.recoverVector y
    some x.get
  else none

theorem findPlan_eq (P : Plan n t) (target : Vector Bool t) :
    findPlan P target=if P.syndrome target.get=ParityBasis.zero P.checks then some (P.recover target.get) else none := by
  unfold findPlan
  by_cases good : P.syndrome target.get=ParityBasis.zero P.checks
  · rw [if_pos ((zero_vector ..).mpr good),if_pos good]; rfl
  · rw [if_neg (fun h=>good ((zero_vector ..).mp h)),if_neg good]

def candidate (es : List (Equation n)) : Option (Bits n) :=
  findPlan (ParityBasis.Dense.report (lhs es)).plan (rhs es)

private theorem candidate_eq (es : List (Equation n)) : candidate es=
    let p := ParityBasis.compile (lhs es)
    if p.syndrome (rhs es).get=ParityBasis.zero p.checks then some (p.recover (rhs es).get) else none := by
  rw [candidate,findPlan_eq,ParityBasis.Dense.report_eq]

theorem candidate_sound (es : List (Equation n)) (x : Bits n) (hit : candidate es=some x) : Satisfies es x := by
  rw [candidate_eq] at hit
  dsimp only at hit
  split at hit
  · rename_i good
    obtain rfl := Option.some.inj hit
    exact (equations_iff ..).mpr (ParityBasis.recover_correct _ _ good)
  · contradiction

theorem candidate_complete (es : List (Equation n)) (x : Bits n) (ok : Satisfies es x) :
    ∃y,candidate es=some y := by
  have good := (ParityBasis.consistent_iff _ _).mpr ⟨x,(equations_iff ..).mp ok⟩
  exact ⟨_,by rw [candidate_eq,if_pos good]⟩

theorem candidate_iff (es : List (Equation n)) : (∃y,candidate es=some y) ↔ ∃x,Satisfies es x :=
  ⟨fun ⟨x,h⟩=>⟨x,candidate_sound es x h⟩,fun ⟨x,h⟩=>candidate_complete es x h⟩

theorem elimination_budget (es : List (Equation n)) :
    let run := ParityBasis.Dense.report (lhs es)
    run.siteReads≤(2*n+1)*es.length^2 ∧ run.xors≤n*es.length^2 ∧ run.pivotEntries≤n*es.length := by
  simpa [lhs] using ParityBasis.Dense.report_cost (lhs es)

end PhysicalPnp.ClauseLocalAffine
