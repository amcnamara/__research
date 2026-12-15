import Std

namespace FiveSquaresForASwitch

abbrev F := Fin 3

def ok (x y z t : F) : Prop :=
  x+y=z+t ∧ (x=y ∨ z=t)

instance (x y z t : F) : Decidable (ok x y z t) := by unfold ok; infer_instance

def eqPair (x y z t : F) : Prop := (x=z ∧ y=t) ∨ (x=t ∧ y=z)

instance (x y z t : F) : Decidable (eqPair x y z t) := by unfold eqPair; infer_instance

set_option maxHeartbeats 24000000

theorem solveLeft : ∀ a b c d : F, a+b=c+d → a=c+d-b := by decide
theorem solveRight : ∀ a b c d : F, a+b=c+d → d=a+b-c := by decide

theorem reduced : ∀ x y z t a b c d : F,
    let e := a+b-y
    let f := c+d-b
    let g := e+z-d
    let h := a+c-t
    ok e y a b → ok f b c d → ok g d e z → ok x h f g → ok a c t h →
      eqPair x y z t := by decide

theorem necessary (x y z t a b c d e f g h : F)
    (o : ok e y a b) (p : ok f b c d) (q : ok g d e z)
    (r : ok x h f g) (s : ok a c t h) : eqPair x y z t := by
  have he := solveLeft _ _ _ _ o.1
  have hf := solveLeft _ _ _ _ p.1
  have hg := solveLeft _ _ _ _ q.1
  have hh := solveRight _ _ _ _ s.1
  subst g; subst e; subst f; subst h
  exact reduced x y z t a b c d o p q r s

theorem lift : ∀ x y z t : F, eqPair x y z t →
    let m := 0-x-y
    let e := m+m-y
    let g := e+z-m
    let h := m+m-t
    ok e y m m ∧ ok m m m m ∧ ok g m e z ∧ ok x h m g ∧ ok m m t h := by decide

theorem orthogonal : ∀ x y z t a b c d : F,
    x+y=z+t → a+b=c+d → ((x=y ∧ c=d) ∨ (z=t ∧ a=b)) →
      x*a + y*b = z*c + t*d := by decide

theorem lines : ∀ a b : F, a=0 ∨ b=0 ∨ a=b ∨ a+b=0 := by decide

#print axioms necessary
#print axioms lift
#print axioms orthogonal
#print axioms lines

end FiveSquaresForASwitch
