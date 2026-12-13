namespace HallVoteExceptions

variable {W : Type}

/-- Two common values with one permitted exception each, evaluated
on two distinct profiles that belong to both boxes. -/
theorem opposite {u v x y : W} (distinct : u ≠ v)
    (left : x = u ∨ y = u) (right : x = v ∨ y = v) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  rcases left with a | a <;> rcases right with b | b
  · exact False.elim (distinct (a.symm.trans b))
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨b,a⟩
  · exact False.elim (distinct (a.symm.trans b))

/-- A change of the spectator choice between the shared inputs
forces the price floor at their meet. -/
theorem meet {u v x y z : W} {k m : Nat} (distinct : u ≠ v)
    (left : x = u ∨ y = u) (right : x = v ∨ y = v)
    (floor : k ≤ m) (first : x ≠ z → m < k+1) (second : y ≠ z → m < k+1) :
    m = k := by
  have diff : x ≠ y := by
    intro e
    rcases opposite distinct left right with ⟨a,b⟩ | ⟨a,b⟩
    · exact distinct (a.symm.trans (e.trans b))
    · exact distinct (b.symm.trans (e.symm.trans a))
  apply Nat.le_antisymm _ floor
  apply Nat.le_of_not_lt
  intro more
  have hx : x = z := Classical.byContradiction fun ne =>
    Nat.not_lt_of_ge more (first ne)
  have hy : y = z := Classical.byContradiction fun ne =>
    Nat.not_lt_of_ge more (second ne)
  exact diff (hx.trans hy.symm)

#print axioms opposite
#print axioms meet
end HallVoteExceptions
