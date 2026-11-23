import PhysicalPnp.ClauseOccurrenceQuotientRows
import PhysicalPnp.ClauseImplicationTrianglesOccurrence
import PhysicalPnp.ClauseEqualityQuotient

/-! The public triangle detector and representative compiler recover exactly
the occurrence encoding's source variables. No copy labels are supplied to
either computation. -/
namespace PhysicalPnp.ClauseOccurrenceQuotient

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseOccurrenceCycle
open ClauseLocalBlocks (ByScopeAffine Narrow)
open ClauseImplicationTriangles (linked equations)
open ClauseEqualityQuotient (rep quotient Agrees)

def edges (A : Source n m) := linked (formula A)

theorem class_iff (A : Source n m) (i j : Fin (sites n m)) :
    rep (edges A) i=rep (edges A) j ↔ owner A i=owner A j := by
  rw [ClauseEqualityQuotient.rep_iff]
  constructor
  · intro all
    let test (k : Fin n) := decide (owner A i=k)
    have agrees := (ClauseImplicationTriangles.agrees_iff ..).mp
      (ClauseImplicationTriangles.occurrence_lift A test)
    have same := all (lift A test) agrees
    simpa only [lift_owner,Function.comp_apply,test,decide_true,decide_eq_true_eq] using same.symm
  · intro same y agrees
    have all := (ClauseImplicationTriangles.occurrence_iff A y).mp
      ((ClauseImplicationTriangles.agrees_iff ..).mpr agrees)
    calc y i = (project n m y) (owner A i) := congrFun (all.trans (lift_owner ..)) i
         _ = (project n m y) (owner A j) := congrArg _ same
         _ = y j := (congrFun (all.trans (lift_owner ..)) j).symm

private theorem original_fixed (A : Source n m) (i : Fin n) : rep (edges A) (data m i)=data m i := by
  let r := rep (edges A) (data m i)
  have low : r.val ≤ i.val := ClauseEqualityQuotient.rep_le (edges A) (data m i)
  let k : Fin n := ⟨r.val,lt_of_le_of_lt low i.isLt⟩
  have locate : r=data m k := Fin.ext rfl
  have same := (class_iff A r (data m i)).mp (ClauseEqualityQuotient.rep_fixed (edges A) (data m i))
  rw [locate, owner_data, owner_data] at same
  exact locate.trans (congrArg (data m) same)

/-- With the canonical numbering, all original sites precede every copy.
The computed label is exactly the corresponding original site. -/
theorem representative (A : Source n m) (j : Fin (sites n m)) :
    rep (edges A) j=data m (owner A j) :=
  ((class_iff A j (data m (owner A j))).mpr (owner_data ..).symm).trans (original_fixed ..)

def dataEmbedding (n m : ℕ) : Fin n ↪ Fin (sites n m) := ⟨data m,fun i j h=>by simpa [data] using h⟩

theorem quotient_list (A : Source n m) : quotient (edges A) (formula A) =
    (original A).relabel (data m) ++
    (tautologies A (data m) ++ (tautologies A (data m) ++ tautologies A (data m))) := by
  change (formula A).relabel (rep (edges A))=_
  rw [show rep (edges A)=data m∘owner A from funext (representative A)]
  exact full_list ..

theorem by_scope (A : Source n m) (aff : ByScopeAffine (original A)) :
    ByScopeAffine (quotient (edges A) (formula A)) := by
  change ByScopeAffine ((formula A).relabel (rep (edges A)))
  rw [show rep (edges A)=data m∘owner A from funext (representative A)]
  exact affine_relabel A (dataEmbedding n m) aff

theorem quotient_eval (A : Source n m) (y : Bits (sites n m)) :
    (quotient (edges A) (formula A)).eval y=(original A).eval (project n m y) := by
  change ((formula A).relabel (rep (edges A))).eval y=_
  rw [show rep (edges A)=data m∘owner A from funext (representative A)]
  exact whole_value ..

theorem quotient_sat (A : Source n m) :
    (∃ y,(quotient (edges A) (formula A)).eval y=true) ↔ ∃x,(original A).eval x=true := by
  constructor
  · rintro ⟨y,h⟩; exact ⟨_,(quotient_eval A y).symm.trans h⟩
  · rintro ⟨x,h⟩; exact ⟨lift A x,by simpa only [quotient_eval,project_lift] using h⟩

theorem encode_by_scope (F : Formula n) (slots : ThreeSlots F) (aff : ByScopeAffine F) :
    ByScopeAffine (quotient (linked (encode F slots)) (encode F slots)) := by
  exact by_scope (source F slots) (by simpa using aff)

end PhysicalPnp.ClauseOccurrenceQuotient
