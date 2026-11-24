import PhysicalPnp.ClauseProductMean
import PhysicalPnp.ClauseSparseEliminatePadding
import PhysicalPnp.ClauseLinearProbe

/-! A calibrated high-temperature measurement of a ternary clause gadget.
Pin its host bit and randomize every other bit independently and fairly.
Four times the difference in the mean number of violated clauses is the
positive-minus-negative occurrence count of the host. Equal conditional
energy profiles thus forbid changing the parity of a host's degree. -/
namespace PhysicalPnp.ClauseThermalPort

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseProductMean (bitMass clause mean)
open ClauseSparseEliminate (rowCost weight occurrences)

/-- Product measure assigning probability one to the chosen host value. -/
def pinned (i : Fin n) (b : Bool) (j : Fin n) : ℚ :=
  if j=i then (if b then 1 else 0) else 1/2

private theorem fair (s : Bool) : bitMass (1/2) (!s)=1/2 := by cases s <;> norm_num [bitMass]

private theorem row_response (c : CNF.Clause (Fin n)) (shape : (c.map Prod.fst).Nodup ∧ c.length=3)
    (i : Fin n) :
    4*(clause c (pinned i false)-clause c (pinned i true)) =
    (rowCost (weight (i,true)) c:ℚ)-rowCost (weight (i,false)) c := by
  rw [ClauseProductMean.clause_distinct _ _ shape.1,ClauseProductMean.clause_distinct _ _ shape.1]
  rcases c with _|⟨⟨u,s⟩,c⟩
  · simp at shape
  rcases c with _|⟨⟨v,t⟩,c⟩
  · simp at shape
  rcases c with _|⟨⟨w,r⟩,c⟩
  · simp at shape
  rcases c with _|⟨x,c⟩
  · have distinct := shape.1
    simp at distinct
    by_cases a : u=i
    · subst u
      have vo : v≠i := fun h=>distinct.1.1 h.symm
      have wo : w≠i := fun h=>distinct.1.2 h.symm
      cases s <;> norm_num [rowCost,weight,pinned,vo,wo,fair,bitMass]
    · by_cases b : v=i
      · subst v
        have wo : w≠i := fun h=>distinct.2 h.symm
        cases t <;> norm_num [rowCost,weight,pinned,a,wo,fair,bitMass]
      · by_cases d : w=i
        · subst w
          cases r <;> norm_num [rowCost,weight,pinned,a,b,fair,bitMass]
        · norm_num [rowCost,weight,pinned,a,b,d,fair]
  · simp at shape

theorem response (F : Formula n) (proper : ClauseLinearProbe.Proper F) (i : Fin n) :
    4*(mean F (pinned i false)-mean F (pinned i true)) =
      (occurrences F i true:ℚ)-occurrences F i false := by
  induction F with
  | nil=>simp [mean,occurrences]
  | cons c cs ih=>
    have head := row_response c (proper c List.mem_cons_self) i
    have tail := ih (fun d hd=>proper d (List.mem_cons_of_mem _ hd))
    change 4*((clause c _+mean cs _)-(clause c _+mean cs _))=
      ((0+rowCost _ c+occurrences cs i true:ℕ):ℚ)-((0+rowCost _ c+occurrences cs i false:ℕ):ℚ)
    push_cast
    linarith

theorem neutral_iff (F : Formula n) (proper : ClauseLinearProbe.Proper F) (i : Fin n) :
    mean F (pinned i false)=mean F (pinned i true) ↔ occurrences F i true=occurrences F i false := by
  have h := response F proper i
  constructor
  · intro same
    exact_mod_cast (show (occurrences F i true:ℚ)=occurrences F i false by linarith)
  · intro same
    rw [same] at h
    linarith

theorem even_of_neutral (F : Formula n) (proper : ClauseLinearProbe.Proper F) (i : Fin n)
    (same : mean F (pinned i false)=mean F (pinned i true)) : Even (ClauseLinearFold.degree F i) := by
  rw [←ClauseSparseEliminate.degree_split,(neutral_iff F proper i).mp same]
  exact ⟨_,rfl⟩

end PhysicalPnp.ClauseThermalPort
