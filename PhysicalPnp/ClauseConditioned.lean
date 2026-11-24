import PhysicalPnp.ClauseFrontierFlatCount
import PhysicalPnp.ClauseFrontierAffineProjection

/-! What single-site conditioned clause-failure counts identify on a known affine
candidate space. Every intersection of failed clauses is defined by coordinate pins. -/
namespace PhysicalPnp.ClauseConditioned

open Std.Sat (CNF)
open ClauseLocalAffine (Bits Equation Satisfies)
open ClauseFrontierFlatCount (Lit pinned failureCount failureCount_eq mem_failures pinned_iff)

/-- The number of affine candidates satisfying this one pin and failing all listed clauses. -/
def count (es : List (Equation n)) (cs : CNF (Fin n)) (l : Lit n) : ℕ :=
  failureCount (pinned es [l]) cs

theorem count_pos (es : List (Equation n)) (cs : CNF (Fin n)) (l : Lit n) :
    0<count es cs l ↔ ∃ y : Bits n, Satisfies es y ∧ y l.1=l.2 ∧ ∀ c∈cs,c.eval y=false := by
  simp only [count,failureCount_eq,Finset.card_pos,Finset.Nonempty,mem_failures,pinned_iff,
    List.mem_singleton,forall_eq,and_assoc]

/-- Two integer entries per site. The affine Gaussian reports use no enumeration
over assignments. The vector retains the exact coordinates of every marginal. -/
def table (es : List (Equation n)) (cs : CNF (Fin n)) : Vector (ℕ×ℕ) n :=
  Vector.ofFn fun i=>(count es cs (i,false),count es cs (i,true))

def readTable (v : Vector (ℕ×ℕ) n) (x : Bits n) : Bool :=
  (List.finRange n).all (fun i=>decide (0<(if x i then (v.get i).2 else (v.get i).1)))

/-- The coordinate marginals of any one failure intersection completely recover
that intersection inside its known affine space, for arbitrary clause width. -/
theorem table_exact (es : List (Equation n)) (cs : CNF (Fin n)) (x : Bits n)
    (candidate : Satisfies es x) :
    readTable (table es cs) x=true ↔ ∀ c∈cs,c.eval x=false := by
  have value (i : Fin n) :
      (if x i then ((table es cs).get i).2 else ((table es cs).get i).1) =
        count es cs (i,x i) := by cases h : x i <;> simp [h,table,Vector.get]
  simp only [readTable,value,List.all_eq_true,decide_eq_true_eq,List.mem_finRange,true_implies]
  constructor
  · intro all_
    apply (ClauseFrontierFlatCount.fail_iff cs x).mp
    intro l hl
    obtain ⟨y,_,same,failed⟩ := (count_pos es cs (l.1,x l.1)).mp (all_ l.1)
    exact same.symm.trans ((ClauseFrontierFlatCount.fail_iff cs y).mpr failed l hl)
  · intro failed i
    exact (count_pos es cs (i,x i)).mpr ⟨x,candidate,rfl,failed⟩

/-- Replacing each residual row by its one-pin failure table preserves the complete
set of models of any packed CNF when the public affine equations are retained. -/
theorem models_iff (F : CNF (Fin n)) (x : Bits n) :
    F.eval x=true ↔ Satisfies (ClauseFrontierAffine.constraints F) x ∧
      ∀c∈ClauseFrontierAffine.residual F, readTable (table (ClauseFrontierAffine.constraints F) [c]) x=false := by
  constructor
  · intro good
    have necessary := ClauseFrontierAffine.needed F x good
    refine ⟨necessary,?_⟩
    intro c member
    apply Bool.eq_false_iff.mpr
    intro hit
    have failed := (table_exact _ _ x necessary).mp hit c (by simp)
    have yes := List.all_eq_true.mp good c ((ClauseFrontierAffine.residual_mem F c).mp member).1
    simp_all
  · rintro ⟨candidate,no⟩
    rw [ClauseFrontierAffine.substitution F x candidate]
    apply List.all_eq_true.mpr
    intro c hc
    cases h : c.eval x with
    | true => rfl
    | false =>
      have hit := (table_exact _ [c] x candidate).mpr (by simpa using h)
      rw [no c hc] at hit
      contradiction

end PhysicalPnp.ClauseConditioned
