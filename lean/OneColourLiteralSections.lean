import Mathlib.Data.Fintype.Basic

/-! Two support arguments for the signed cubic matching print. -/
namespace OneColourLiteralSections

/-- A function on the three possible occupied positions is either constant
or depends on one indicator, with optional complementation. -/
theorem oneLiteral (f : Fin 3 → Bool) :
    ∃ (i : Fin 3) (keep flip : Bool),
      ∀ j : Fin 3, f j = (flip ^^ (keep && (i == j))) := by
  have table : ∀ a b c : Bool, ∃ (i : Fin 3) (keep flip : Bool),
      ∀ j : Fin 3, (if j == 0 then a else if j == 1 then b else c)
                  = (flip ^^ (keep && (i == j))) := by decide
  obtain ⟨i, keep, flip, h⟩ := table (f 0) (f 1) (f 2)
  refine ⟨i, keep, flip, fun j => ?_⟩
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 j with rfl | rfl | rfl
  · exact h 0
  · exact h 1
  · exact h 2

/-- The required four, three and two coordinate domains in the support
of local probabilities. The middle pair of arguments of `four` are the
majorities of the first site. The last one is the next site's first majority.
The two rare bits never need to occupy a common five-coordinate table. -/
theorem consecutive
    (four : Bool → Bool → Bool → Bool → Prop)
    (next : Bool → Bool → Bool → Prop)
    (pair : Bool → Bool → Prop)
    (extend : pair true true → ∃ w, next true true w)
    (project : ∀ x y w, next x y w → ∃ u v, four x u v w)
    (local1 : ∀ u v w, four true u v w → u = false ∧ v = false)
    (local2 : ∀ x w, next x true w → w = false)
    (cyclic : ∀ x, ¬ four x false false false) : ¬ pair true true := by
  intro bad
  obtain ⟨w, hw⟩ := extend bad
  obtain ⟨u, v, q⟩ := project true true w hw
  obtain ⟨rfl, rfl⟩ := local1 u v w q
  cases local2 true w hw
  exact cyclic true q

#print axioms oneLiteral
#print axioms consecutive
end OneColourLiteralSections
