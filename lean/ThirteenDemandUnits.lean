namespace ThirteenDemandUnits

theorem fourteen (D h : Int) (hD : 14 ≤ D) :
    ∃ j : Int, 0 ≤ j ∧ j ≤ D ∧ (2*j-D-h) % 15 = 0 := by
  exact ⟨(8*(D+h))%15, by omega⟩

theorem thirteen (j : Int) (hj : 0 ≤ j ∧ j ≤ 13) : (2*j-13) % 15 ≠ 0 := by
  omega

theorem shrinkVariation (u v h : Int) (hle : u ≤ v)
    (hp : (v-u) % 2 = 0)
    (gap : ∀ i : Int, 0 ≤ i → i ≤ v → (2*i-v-h)%15 ≠ 0) :
    ∀ j : Int, 0 ≤ j → j ≤ u → (2*j-u-h)%15 ≠ 0 := by
  intro j hj hi
  have g := gap (j+(v-u)/2) (by omega) (by omega)
  omega

/-- Both fields use the same signed raw-coordinate term count M. -/
theorem centerOffset (x a neg M : Int) (copies : M = a + 2*neg) :
    2*(x+neg)-M = 2*x-a := by omega

/-- The two centered rows have an integer witness at the same midpoint. -/
theorem midpoint (a b : Int) :
    2*(5*a) = 9*a+a ∧ (5*a+a)%3 = 0 ∧
    2*(4*b) = 9*b-b ∧ (4*b+b)%5 = 0 ∧
    2*(5*a-4*b) = 9*(a-b)+(a+b) := by omega

theorem minimum (a b : Int) (tag : (b-4*a)%15 = 0) (cost : 9*(if a < 0 then -a else a)
    + (if b < 0 then -b else b) ≤ 13) :
    (a=0 ∧ b=0) ∨ (a=1 ∧ b=4) ∨ (a= -1 ∧ b= -4) := by
  have steps : a=0 ∨ a=1 ∨ a= -1 := by
    split at cost <;> split at cost <;> omega
  rcases steps with rfl|rfl|rfl <;> split at cost <;> split at cost <;> omega

theorem marker (a b x y : Int) (off : x=0 ∨ x=1) (pin : y=0 ∨ y=1)
    (size : 0 ≤ a ∧ a ≤ 9 ∧ 0 ≤ b ∧ b ≤ 1)
    (row : (a+4*b+x+y)%15=0) :
    x=y ∧ a=9*x ∧ b=x := by
  have ends : a+4*b+x+y=0 ∨ a+4*b+x+y=15 := by omega
  omega

#print axioms fourteen
#print axioms thirteen
#print axioms shrinkVariation
#print axioms centerOffset
#print axioms midpoint
#print axioms minimum
#print axioms marker

end ThirteenDemandUnits
