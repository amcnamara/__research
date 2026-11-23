import PhysicalPnp.ClauseAffineFilterMask
import PhysicalPnp.ClauseLocalAffineLinear
import PhysicalPnp.ParityBasisColumnCost
import PhysicalPnp.ClauseEnergyPolynomialCost

/-! Use the complete linear system to test one proposed local row before
constructing a SAT witness. The probe computes only consistency. Its meter
charges Gaussian row work, syndrome work, list copies and bit tests. -/

namespace PhysicalPnp.ClauseAffineFilter

open ClauseLocalAffine (Bits Block Equation holds Pass Satisfies lhs rhs)
open ClauseEnergyPolynomial (Meter)

def probe (es : List (Equation n)) : Meter Bool :=
  let build := ParityBasis.Dense.report (lhs es)
  let syn := ParityBasis.Dense.run build.plan (rhs es)
  ⟨decide (syn.value=Vector.replicate build.plan.checks false),
    build.siteReads+build.xors+build.pivotEntries+syn.work+(n*(n+1)+4)*es.length+1⟩

theorem probe_iff (es : List (Equation n)) :
    (probe es).value=true ↔ ∃x,Satisfies es x := by
  simp only [probe,decide_eq_true_eq]
  let p := (ParityBasis.Dense.report (lhs es)).plan
  let z := (ParityBasis.Dense.run p (rhs es)).value
  have seen := ParityBasis.Dense.run_eq p (rhs es)
  change ParityBasis.Dense.read z=p.syndrome (rhs es).get at seen
  have empty : z=Vector.replicate p.checks false ↔ p.syndrome (rhs es).get=ParityBasis.zero _ := by
    rw [←seen]
    constructor
    · rintro h; rw [h]; funext i; simp [ParityBasis.Dense.read,ParityBasis.zero]
    · intro h
      apply Vector.ext
      intro j hj
      simpa [ParityBasis.Dense.read,ParityBasis.zero] using congrFun h ⟨j,hj⟩
  rw [empty]
  change (ParityBasis.Dense.report (lhs es)).plan.syndrome (rhs es).get=ParityBasis.zero _ ↔ _
  rw [ParityBasis.Dense.report_eq,ParityBasis.consistent_iff]
  exact exists_congr fun x=>(ClauseLocalAffine.equations_iff es x).symm

def probeBudget (n t : ℕ) := (3*n+6)*t^2+(n*(n+1)+n+4)*t+1

theorem probe_work (es : List (Equation n)) : (probe es).work≤probeBudget n es.length := by
  obtain ⟨reads,xors,pivots⟩ := ClauseLocalAffine.elimination_budget es
  have syndrome := ParityBasis.Dense.run_work (ParityBasis.Dense.report (lhs es)).plan (rhs es)
  have count : (lhs es).length=es.length := List.length_map ..
  simp only [count] at syndrome
  dsimp only [probe,probeBudget]
  nlinarith only [reads,xors,pivots,syndrome]

def extendible (es : List (Equation n)) (B : Block n) (y : Bits B.address.length) :=
  (probe (es++pins B y)).value

theorem extendible_iff (es : List (Equation n)) (B : Block n) (y : Bits B.address.length) :
    extendible es B y=true ↔ ∃x,Satisfies es x ∧ B.localWord x=y := by
  rw [extendible,probe_iff]
  refine exists_congr fun x=>?_
  rw [←pins_iff]
  simp only [Satisfies,List.mem_append,or_imp,forall_and]

def screen (bs : List (Block n)) (es : List (Equation n)) := mask bs (extendible es)

theorem preserves (bs : List (Block n)) (es : List (Equation n))
    (necessary : ∀x,Pass bs x → Satisfies es x) (x : Bits n) :
    Pass (screen bs es) x ↔ Pass bs x := by
  rw [screen,pass_mask]
  exact ⟨And.left,fun hx=>⟨hx,fun B _=>(extendible_iff ..).mpr ⟨x,necessary x hx,rfl⟩⟩⟩

end PhysicalPnp.ClauseAffineFilter
