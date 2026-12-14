namespace SeparatedPrimePivotCounts

structure Part where
  e : Nat -- new edges
  j : Nat -- fresh groups
  r : Nat -- support of one monomial on this component
  t : Nat -- selected pivots
  spread : 7*e < 4*j
  minimal : 2*j ≤ 2*r + 3*e
  distant : 2 ≤ t → 4*t ≤ e
  isolated : e = 0 → j = 1

def Sharp (x : Part) : Prop :=
  x.r = 1 ∧ x.t = 1 ∧
  ((x.e = 0 ∧ x.j = 1) ∨ (x.e = 1 ∧ x.j = 2) ∨ (x.e = 2 ∧ x.j = 4))

theorem cost (x : Part) : x.t ≤ x.r := by
  have := x.spread
  have := x.minimal
  have := x.distant
  omega

theorem equality (x : Part) (h : x.r ≤ x.t) : Sharp x := by
  have := x.spread
  have := x.minimal
  have := x.distant
  have := x.isolated
  have top : x.e < 4 := by omega
  by_cases big : x.e = 3
  · omega
  by_cases mid : x.e = 2 <;> unfold Sharp <;> omega

theorem total (xs : List Part) : (xs.map Part.t).sum ≤ (xs.map Part.r).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.add_le_add (cost x) ih

theorem allSharp (xs : List Part)
    (cap : (xs.map Part.r).sum ≤ (xs.map Part.t).sum) :
    ∀ x ∈ xs, Sharp x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons] at cap
    have lead := cost x
    have tail := total xs
    intro y hy
    rcases List.mem_cons.mp hy with e|e
    · subst y
      exact equality x (by omega)
    · exact ih (by omega) y e

#print axioms cost
#print axioms equality
#print axioms allSharp
end SeparatedPrimePivotCounts
