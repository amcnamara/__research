import Init

namespace PrimeWindowCopy

def window (h x : Int) : Prop := (x - h + 2) % 13 < 5

/-- The two possible letters give different absolute offsets on their two tests. -/
theorem pins {x : Int} (lo : 0 ≤ x) (hi : x < 13) :
    (window 2 x ∧ window (-1) x) ↔
      ((x = 0 ∧ x - 2 = -2 ∧ x + 1 = 1) ∨
       (x = 1 ∧ x - 2 = -1 ∧ x + 1 = 2)) := by
  unfold window
  omega

theorem link {x y : Int} (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) :
    window 2 (x-y) ↔ y ≤ x := by
  unfold window
  omega

/-- The same occurrence appears at both ends. No starting bit is supplied. -/
theorem ring {k : Nat} {x : Nat → Int}
    (h : ∀ i ≤ k, x i = 0 ∨ x i = 1)
    (step : ∀ i < k, window 2 (x i - x (i+1)))
    (closed : x k = x 0) :
    ∀ i ≤ k, x i = x 0 := by
  have path : ∀ j ≤ k, ∀ i ≤ j, x j ≤ x i := by
    intro j
    induction j with
    | zero =>
      intro _ i hi
      have : i = 0 := by omega
      subst i
      omega
    | succ j ih =>
      intro hj i hi
      have next := (link (h j (by omega)) (h (j+1) hj)).mp (step j hj)
      by_cases same : i = j+1
      · subst i
        omega
      · have prev := ih (by omega) i (by omega)
        omega
  intro i hi
  have up := path i hi 0 (by omega)
  have down := path k (by omega) i hi
  omega

theorem activate {x y z : Int}
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    window 2 (x+y+z) ∧
    (window 3 (x+y+z) ↔ x = 1 ∨ y = 1 ∨ z = 1) := by
  unfold window
  omega

end PrimeWindowCopy

#print axioms PrimeWindowCopy.pins
#print axioms PrimeWindowCopy.link
#print axioms PrimeWindowCopy.ring
#print axioms PrimeWindowCopy.activate
