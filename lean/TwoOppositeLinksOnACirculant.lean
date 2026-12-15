import Std

namespace OppositeLinks

abbrev F := Fin 3

-- This is a translation of all readings, so it leaves both tests invariant.
theorem center : ∀ e g h u : F,
    ((g+u)+(h+u)=0 ↔ u=g+h) ∧
    (e+(g+h) = e+g+h) ∧ (g+(g+h) = 0-(h+(g+h))) := by decide

theorem localTest : ∀ z c left right : F,
    (z-(c-left)=c-left ∨ z-(c-right)=c-right) ↔
    (left=z+c ∨ right=z+c) := by decide

-- The arc of step d at i-d is c-left, with left the preceding window.
-- The other arriving arc uses the next window, left minus a plus z.
theorem conservation : ∀ z c left a : F,
    (c-left)+(a-(c-(left-a+z)))=z := by decide

-- In a gap between pairs of negative ones a zero sees both
-- occurrences of a pair within the window on at least one side.
theorem gap (d length before after j : Nat)
    (prev : d+1 ≤ before) (next : d+1 ≤ after)
    (high : length ≤ 2*d-2) (step : d≥4)
    (inside : 2≤j ∧ j<length) :
    (j≤d-1 ∨ length+1-j≤d-1) ∧
    j+before-1>d-1 ∧ length+after-j>d-1 := by omega

-- Two reversed local choices must solve this homogeneous system.
theorem rigid : ∀ a b x y : F, a*b ≠ 1 →
    x+a*y=0 → b*x+y=0 → x=0 ∧ y=0 := by decide

def kernel : Fin 8 → F
  | 0 => 0
  | 1 => 2
  | 2 => 1
  | 3 => 1
  | 4 => 0
  | 5 => 1
  | 6 => 2
  | 7 => 2

-- For 3 through n-3 the forward impulse response is periodic.
theorem reverseProduct : ∀ i : Fin 8,
    kernel i * kernel (3-i) ≠ 1 := by decide

#print axioms center
#print axioms localTest
#print axioms conservation
#print axioms gap
#print axioms rigid
#print axioms reverseProduct

end OppositeLinks
