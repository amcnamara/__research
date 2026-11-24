import PhysicalPnp.FixedSearchRace
import PhysicalPnp.HistoryBoundaryDependRawControl

/-! Compare two actual searches on the very same public raw word. For every
polynomial, a repeated unit makes the dependency solver exceed it while
the checked program search succeeds in the initial stage. -/
namespace PhysicalPnp.FixedSearch

open Std.Sat
open HistoryBoundaryDepend

theorem constant_choices (b : Bool) (F : CNF (Fin d)) (is : List (Fin d)) :
    (choose (fun _ => b) F is).bits = is.map (fun _ => !b) := by
  induction is generalizing F with
  | nil => rfl
  | cons i is ih => simp [choose,ih]

theorem all_true_hit {x : Word} (found : Raw.testAllTrue x = true) : (search 0 x).isSome = true := by
  cases h : HistoryCNF.parse x with
  | none => simp [Raw.testAllTrue,h] at found
  | some F =>
    have yes : F.eval (fun _=>true) = true := by simpa [Raw.testAllTrue,h] using found
    have dense : (SpectralRawFormula.pack F).formula.eval (fun _=>true) = true := by
      rw [←SpectralRawFormula.restore F] at yes
      simpa only [CNF.eval_relabel] using yes
    apply (search_hits 0 x).mpr
    refine ⟨0,le_rfl,(stage_hits 0 x).mpr ⟨0,le_rfl,?_⟩⟩
    change (trial (fun _=>false) x).isSome = true
    have loaded : SpectralRawFormula.parse x = some (SpectralRawFormula.pack F) := by rw [SpectralRawFormula.parse,h]; rfl
    rw [trial,loaded]
    dsimp only [Option.bind]
    simp only [constant_choices,
      Bool.not_false,←List.ofFn_eq_map,assignment_full,dense,if_true,Option.isSome_some]

theorem same_file_cost (p : Polynomial ℕ) (minimum : ℕ) : ∃ x : Word, minimum < x.length ∧
    HistoryCNF.BinarySAT x ∧ p.eval x.length < (Raw.run x).trajectories ∧ (search 0 x).isSome = true := by
  obtain ⟨n,large,slow⟩ := Raw.units_exceed p minimum
  have hit := all_true_hit (Raw.units_all_true (n+1))
  exact ⟨_,large,yes_of_hit hit,slow,hit⟩

end PhysicalPnp.FixedSearch
