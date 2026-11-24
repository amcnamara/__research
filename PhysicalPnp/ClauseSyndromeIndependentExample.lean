import PhysicalPnp.ClauseSyndromeIndependentSolver

/-! A dense-column control. The positive target needs opposite rails of the two
cells. The middle target is in the binary span, but would need both ends of
the first cell. The last target already fails the Gaussian test. -/
namespace PhysicalPnp.ClauseSyndrome.Independent.Example

def cells : List (Cell 4) := [⟨{0,3},{1,3}⟩,⟨∅,{2,3}⟩]

private theorem dictionary : basis cells=[{0,3},{1,3},{2,3}] := by decide +kernel

theorem detected : recognized cells=true := by
  change check (basis cells)=true
  rw [check_iff,dictionary]
  simp only [Free]
  decide +kernel

theorem not_literal_axes : ¬Axis.Aligned cells := by
  intro axes
  have h:=(axes ⟨{0,3},{1,3}⟩ (List.mem_cons_self ..)).1
  exact (by decide +kernel : ¬({0,3} : Signal 4).card≤1) h

theorem misses_fixed_rails : ({0,2} : Signal 4)∉span (cells.map Cell.left) ∧
    ({0,2} : Signal 4)∉span (cells.map Cell.right) := by decide +kernel

theorem mixed_hit : (solve cells {0,2}).isSome=true ∧ reading cells [.left,.right]=some {0,2} :=
  ⟨(complete cells detected _).mpr (by decide +kernel),by decide +kernel⟩

theorem in_span_miss : ({0,1} : Signal 4)∈span (basis cells) ∧ (solve cells {0,1}).isSome=false := by
  refine ⟨by decide +kernel,Bool.eq_false_iff.mpr ?_⟩
  exact fun h=>(by decide +kernel : ({0,1} : Signal 4)∉outputs cells) ((complete cells detected _).mp h)

theorem outside_miss : coordinates cells {3}=none ∧ solve cells {3}=none := by
  have miss : targetFor (basis cells) {3}=none := by
    cases eq : targetFor (basis cells) {3} with
    | none=>rfl
    | some u=>
      have h:=(target_possible (basis cells) {3}).mp (by simp [eq])
      exact ((by decide +kernel : ({3} : Signal 4)∉span (basis cells)) h).elim
  exact ⟨miss,by simp [solve,solveWith,show check (basis cells)=true from detected,miss]⟩

end PhysicalPnp.ClauseSyndrome.Independent.Example
