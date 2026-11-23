import PhysicalPnp.ClauseLinearTwoProbeRaw
import PhysicalPnp.ClauseLinearWord

/-! Apply the all-pairs probe to the public SAT encoding and to the 35-site
matched pair. Every setting has a feasible binary candidate even on the
unsatisfiable member; the final original-clause check rejects every such
candidate there. -/
namespace PhysicalPnp.ClauseLinearTwoProbe
open ClauseLinearWord (diagram file cube cubeFile geometry)

theorem public_word (w : Word) : raw (file w)=some false ∧
    (HistoryCNF.BinarySAT (file w) ↔ HistoryCNF.BinarySAT w) :=
  ⟨serialized_clear _ (ClauseLinearWord.proper w) (ClauseLinearWord.linear w),ClauseLinearWord.equivalent w⟩

theorem control (yes : Bool) : raw (cubeFile yes)=some false ∧ (HistoryCNF.BinarySAT (cubeFile yes) ↔ yes=true) :=
  ⟨serialized_clear _ (ClauseLinearWord.cube_proper yes) (ClauseLinearWord.cube_linear yes),ClauseLinearWord.cube_correct yes⟩

theorem cube_return (yes : Bool) (i : Fin 35) (a : Bool) (j : Fin 35) (b : Bool) (distinct : i≠j) :
    ∃v,candidate (cube yes) i a j b=some v ∧ Feasible (cube yes) i a j b v.get :=
  returns _ (ClauseLinearWord.cube_proper yes) (ClauseLinearWord.cube_linear yes) i a j b distinct

theorem no_word_checked (w : Word) (unsat : ¬HistoryCNF.BinarySAT w) (i) (a : Bool) (j) (b : Bool) :
    checked (diagram w) i a j b=none := by
  cases h : checked (diagram w) i a j b with
  | none => rfl
  | some v =>
    have model := (checked_sound _ i a j b v h).1
    exact (unsat ((ClauseLinearWord.equivalent w).mp ((HistoryCNF.serialize_sat_iff _).mpr ⟨v.get,model⟩))).elim

theorem cube_no_checked (i : Fin 35) (a : Bool) (j : Fin 35) (b : Bool) : checked (cube false) i a j b=none := by
  cases h : checked (cube false) i a j b with
  | none => rfl
  | some v =>
    have model := (checked_sound _ i a j b v h).1
    have impossibleYes := (ClauseLinearWord.cube_correct false).mp ((HistoryCNF.serialize_sat_iff _).mpr ⟨v.get,model⟩)
    cases impossibleYes

theorem matched : (geometry true,test (cube true))=(geometry false,test (cube false)) := by
  refine Prod.ext ClauseLinearWord.cube_geometry ?_
  funext p q
  by_cases order : p.1<q.1
  · simp [test,order,impossible_false _ (ClauseLinearWord.cube_proper _) (ClauseLinearWord.cube_linear _) _ _ _ _ order.ne]
  · simp [test,order]

/-- Count the actual strict-order tests reached when every answer passes. -/
def testCount (n : ℕ) :=
  let qs := ClausePairProbe.queries n
  (qs.map (fun p=>qs.countP (fun q=>p.1<q.1))).sum

theorem control_tests : testCount 35=2380 := by decide +kernel

end PhysicalPnp.ClauseLinearTwoProbe
