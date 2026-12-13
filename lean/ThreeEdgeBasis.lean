import Std

/-!
Work with the seven columns of one shuffled record plane.
a,b,c are agreements with the omitted assignment. u,v,w are differences
between the pair parameters and their true Boolean products.
-/
namespace ThreeEdgeBasis

def one (b : Bool) : Nat := if b then 1 else 0
def mass (a b c u v w : Bool) : Nat :=
  let f := (b && c) ^^ u
  let g := (a && c) ^^ v
  let h := (a && b) ^^ w
  one f + one g + one h + one (f ^^ g ^^ c) + one (f ^^ h ^^ b) +
    one (g ^^ h ^^ a) + one (f ^^ g ^^ h ^^ a ^^ b ^^ c ^^ true)
theorem exact_unconflicted :
    ∀ a b c u v w : Bool, 1 ≤ mass a b c u v w ∧
      (mass a b c u v w = 1 ↔ (a && b && c) = false ∧
        u = false ∧ v = false ∧ w = false) := by
  decide

-- Two shared representatives can be exchanged exactly when the labels on
-- those two axes both change by the same literal c. Flipping the first two
-- agreements permutes the other five directions.
theorem switch :
    ∀ a b c f g h : Bool,
      let l := f ^^ g ^^ h ^^ a ^^ b ^^ c ^^ true
      let x := f ^^ c
      let y := g ^^ c
      (x ^^ y ^^ c) = (f ^^ g ^^ c) ∧
      (x ^^ l ^^ (!b)) = (g ^^ h ^^ a) ∧
      (y ^^ l ^^ (!a)) = (f ^^ h ^^ b) ∧
      (x ^^ y ^^ l ^^ (!a) ^^ (!b) ^^ c ^^ true) = h := by
  decide

theorem common_difference :
    ∀ b t u v : Bool,
      (∀ x y z : Bool, ((x && z) ^^ ((x ^^ b) && (z ^^ t))) =
                        ((y && z) ^^ ((y ^^ v) && (z ^^ u)))) →
      b = true ∨ t = true →
      b = true ∧ t = false ∧ u = false ∧ v = true := by
  decide

#print axioms exact_unconflicted
#print axioms switch
#print axioms common_difference

end ThreeEdgeBasis
