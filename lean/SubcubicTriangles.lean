import Std

/- The graph need only be a simple union of triangles.
   No regularity, connectivity or edge-connectivity hypothesis is needed. -/
namespace SubcubicTriangles

variable {V : Type} {E : V → V → Prop}
def InFour (a b c d x : V) : Prop := x = a ∨ x = b ∨ x = c ∨ x = d

def DegreeBound (E : V → V → Prop) : Prop :=
  ∀ ⦃x a b c y⦄, E x a → E x b → E x c →
    a ≠ b → a ≠ c → b ≠ c → E x y → y = a ∨ y = b ∨ y = c

theorem tip {x a b y : V}
    (symm : ∀ ⦃u v⦄, E u v → E v u)
    (loopless : ∀ ⦃u v⦄, E u v → u ≠ v)
    (cover : ∀ ⦃u v⦄, E u v → ∃ z, E u z ∧ E v z)
    (deg : DegreeBound E) (ab : E a b) (xa : E x a) (xb : E x b)
    (xy : E x y) : y = a ∨ y = b ∨ E a y ∨ E b y := by
  by_cases ya : y = a
  · exact .inl ya
  by_cases yb : y = b
  · exact .inr (.inl yb)
  obtain ⟨z,xz,yz⟩ := cover xy
  rcases deg xa xb xy (loopless ab) (Ne.symm ya) (Ne.symm yb) xz with za|zb|zy
  · subst z
    exact .inr (.inr (.inl (symm yz)))
  · subst z
    exact .inr (.inr (.inr (symm yz)))
  · exact False.elim (loopless yz (Eq.symm zy))

theorem closed {a b c d x y : V}
    (symm : ∀ ⦃u v⦄, E u v → E v u)
    (loopless : ∀ ⦃u v⦄, E u v → u ≠ v)
    (cover : ∀ ⦃u v⦄, E u v → ∃ z, E u z ∧ E v z)
    (deg : DegreeBound E) (ab : E a b) (ac : E a c) (bc : E b c)
    (ad : E a d) (bd : E b d) (cd : c ≠ d)
    (hx : InFour a b c d x) (xy : E x y) : InFour a b c d y := by
  have A (ay : E a y) : InFour a b c d y :=
    .inr (deg ab ac ad (loopless bc) (loopless bd) cd ay)
  have B (by' : E b y) : InFour a b c d y := by
    rcases deg (symm ab) bc bd (loopless ac) (loopless ad) cd by' with h|h
    · exact .inl h
    · exact .inr (.inr h)
  have T (xa : E x a) (xb : E x b) : InFour a b c d y := by
    rcases tip symm loopless cover deg ab xa xb xy with h|h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact A h
    · exact B h
  rcases hx with h|h|h|h <;> subst x
  · exact A xy
  · exact B xy
  · exact T (symm ac) (symm bc)
  · exact T (symm ad) (symm bd)

-- Every functional on the three choices has even difference weight.
theorem second_difference (u v w : Bool) (h : (u ^^ v) = true) :
    (u ^^ w) = true ∨ (v ^^ w) = true := by
  cases u <;> cases v <;> cases w <;> simp_all

#print axioms tip
#print axioms closed
#print axioms second_difference
end SubcubicTriangles
