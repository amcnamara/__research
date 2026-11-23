import PhysicalPnp.ClauseImplicationTrianglesBoundary

/-! Replace an implication by two clauses with opposite signs on a private
third site. There is a six-site control with three forced data bits, three
free dummy bits and no binary input records. Every local parity hull is
the whole Boolean cube even after grouping the paired clauses. -/
namespace PhysicalPnp.ClauseImplicationTernaryCover

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalAffine (Bits Block Hull)
open ClauseLocalBlocks (scope fiber groups Narrow)
open private splice from PhysicalPnp.ClauseAffineScopeLimit
open private extension from PhysicalPnp.ClauseAffineFixedPoint

def leftClause (u v d : Fin n) (b : Bool) : CNF.Clause (Fin n) := [(u,false),(v,true),(d,b)]
def cover (u v d : Fin n) : Formula n := [leftClause u v d true,leftClause u v d false]

theorem cover_eval (u v d : Fin n) (x : Bits n) : (cover u v d).eval x=(!x u || x v) := by
  cases hu : x u <;> cases hv : x v <;> cases hd : x d <;>
    simp [cover,leftClause,CNF.eval,CNF.Clause.eval,hu,hv,hd]

private theorem disjunction (u v : Fin n) (x : Bits n) :
    CNF.Clause.eval x [(u,false),(v,true)]=(!x u || x v) := by
  cases hu : x u <;> cases hv : x v <;> simp [CNF.Clause.eval,hu,hv]

/-- Every necessary parity equation of this six-row ternary relation is
trivial, for any two distinct endpoints and any choice of dummy address. -/
theorem cover_hull (u v d : Fin n) (distinct : u≠v) (x : Bits n) :
    Hull (fun a=>(cover u v d).eval a) x := by
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := splice ([(u,false),(v,true)] : CNF.Clause (Fin n))
    (by simpa using distinct) (Nat.le_refl 2) x
  apply ClauseLocalAffine.hull_closed
  all_goals apply ClauseLocalAffine.hull_of_mem
  · exact (cover_eval ..).trans ((disjunction ..).symm.trans ha)
  · exact (cover_eval ..).trans ((disjunction ..).symm.trans hb)
  · exact (cover_eval ..).trans ((disjunction ..).symm.trans hc)

def fromSite : Fin 3→Fin 6 := ![0,1,2]
def toSite : Fin 3→Fin 6 := ![1,2,0]
def spare : Fin 3→Fin 6 := ![3,4,5]
def data (x : Bits 6) : Bits 3 := x ∘ fromSite
def positive : CNF.Clause (Fin 6) := [(0,true),(1,true),(2,true)]

def control : Formula 6 := [positive] ++ cover 0 1 3 ++ cover 1 2 4 ++ cover 2 0 5

theorem data_semantics (x : Bits 6) : control.eval x=ClauseImplicationTriangles.triangleOr.eval (data x) := by
  revert x; decide +kernel

theorem models (x : Bits 6) : control.eval x=true ↔ data x=fun _=>true := by
  rw [data_semantics,ClauseImplicationTriangles.triangleOr_models]

theorem model_count : Fintype.card {x : Bits 6 // control.eval x=true}=8 := by decide +kernel

theorem source_records : control.length=7 ∧ ∀c∈control,(c.map Prod.fst).Nodup ∧ c.length=3 := by
  decide +kernel

theorem no_binary : ClauseImplicationTriangles.arcs control=[] := by decide +kernel

theorem no_links : ClauseImplicationTriangles.linked control=[] := by
  simp [ClauseImplicationTriangles.linked,no_binary]

private def reduceRow (c : CNF.Clause (Fin 6)) := if c=positive then c else c.take 2

/-- Each group of original clauses has exactly the pointwise truth
function of a disjunction of at least two distinct data literals. -/
private theorem reduce_control : ∀c∈control,
    ((reduceRow c).map Prod.fst).Nodup ∧ 2≤(reduceRow c).length ∧
      ∀x : Bits 6,(fiber control (scope c)).eval x=(reduceRow c).eval x := by decide +kernel

theorem unrestricted : ClauseAffineFixedPoint.Unrestricted (groups control) := by
  intro x
  apply (ClauseLocalAffine.system_iff _ x).mpr
  intro B mem
  obtain ⟨s,key,small,rfl⟩ := (ClauseLocalBlocks.group_mem control B).mp mem
  obtain ⟨c,hc,rfl⟩ := (ClauseLocalBlocks.key_mem control s).mp key
  let t := ClauseLocalBlocks.build (scope c) small (fiber control (scope c))
  obtain ⟨names,size,eq⟩ := reduce_control c hc
  have hull (v : Bits 6) (good : (reduceRow c).eval v=true) : Hull t.table.get (t.localWord v) :=
    ClauseLocalAffine.hull_of_mem _ _ ((ClauseLocalBlocks.build_read control _ small v).trans ((eq v).trans good))
  obtain ⟨a,b,c,ha,hb,hc,rfl⟩ := splice (reduceRow c) names size x
  exact ClauseLocalAffine.hull_closed _ _ _ _ (hull a ha) (hull b hb) (hull c hc)

theorem every_local_hull (B : Block 6) (mem : B∈groups control) (x : Bits B.address.length) :
    Hull B.table.get x := by
  obtain ⟨whole,rfl⟩ := extension B x
  exact (ClauseLocalAffine.system_iff _ whole).mp (unrestricted whole) B mem

theorem narrow : Narrow control := ClauseLocalBlocks.width_three control fun c hc=>(source_records.2 c hc).2.le

theorem every_round (k : ℕ) :
    (ClauseAffineFilter.refineBlocks^[k]) (groups control)=groups control ∧
    ClauseLocalAffine.solve ((ClauseAffineFilter.refineBlocks^[k]) (groups control))=none := by
  have fail : ClauseLocalAffine.validates (groups control) (ParityBasis.zero _)=false := by
    apply Bool.eq_false_iff.mpr
    intro good
    have ok := (ClauseLocalBlocks.exact _ narrow _).mp ((ClauseLocalAffine.validates_iff ..).mp good)
    exact Bool.noConfusion ((show control.eval (ParityBasis.zero _)=false by decide).symm.trans ok)
  exact ⟨ClauseAffineFixedPoint.every_round _ unrestricted k,by
    rw [ClauseAffineFixedPoint.verdict _ unrestricted k,fail]; rfl⟩

theorem triangle_misses : ClauseImplicationTriangles.pinSearch control=none := by
  have before := (every_round 0).2
  simp only [Function.iterate_zero_apply] at before
  simp [ClauseImplicationTriangles.pinSearch,ClauseImplicationTriangles.survivors_of_no_links control no_links,before]

end PhysicalPnp.ClauseImplicationTernaryCover
