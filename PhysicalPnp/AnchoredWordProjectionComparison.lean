import PhysicalPnp.AnchoredWordProjectionGridPins
import PhysicalPnp.AnchoredWordGrid

/-! The same unmodified input file witnesses both resource statements.
The large dictionary must preserve each occurrence-mask verdict. The
three-sample mesh reads existence after certified existential elimination. -/
namespace PhysicalPnp.AnchoredWordProjection

open AnchoredWord (Ban)
open GridWitnessOrder (file)

theorem same_file (m : ℕ) (hm : 2≤m) (order : AnchoredGrid.Order m) (rules : List Ban)
    (exact_ : AnchoredWord.Grid.Exact order rules) :
    2^((m-10)/4) ≤ rules.length ∧ amplitudes 0 (file m)=some [2,-2,2] :=
  ⟨AnchoredWord.Grid.every_order m hm order rules exact_,grid_amplitudes m 0⟩

theorem beyond_polynomial (p : Polynomial ℕ) (start : ℕ) :
    ∃ m > start, amplitudes 0 (file m)=some [2,-2,2] ∧
      ∀ (order : AnchoredGrid.Order m) (rules : List Ban), AnchoredWord.Grid.Exact order rules →
        p.eval (file m).length < rules.length := by
  obtain ⟨m,large,_,all⟩ := AnchoredWord.Grid.superpolynomial p start
  exact ⟨m,large,grid_amplitudes m 0,all⟩

end PhysicalPnp.AnchoredWordProjection
