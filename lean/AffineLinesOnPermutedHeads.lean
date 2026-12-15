import Std

namespace AffineLinesOnPermutedHeads

abbrev F := Fin 3

/-- The conserved increment and the equality test use different shifts. -/
theorem seam : ∀ t l r a b : F,
    (t-l-r+a)+(l+b)=t+a+b-r ∧
    (t-l-r+a=l+b ↔ r-l=t+a-b) := by
  decide +kernel

/-- Jump to the right at site i, to the left at i+1. -/
theorem common : ∀ t a d x : F,
    (x-(x+t+a)=t+d ↔ t=d+a) := by
  decide +kernel

/-- Among the even-indexed gaps 0,2,4,6 two share a preferred flux. -/
theorem separated : ∀ a b c d : F,
    a=b ∨ a=c ∨ a=d ∨ b=c ∨ b=d ∨ c=d := by
  decide +kernel

/-- Two successive comparisons of split positions cannot both vanish. -/
theorem independent : ∀ u v : F,
    u-v≠0 ∨ (u+1)-(v-1)≠0 := by
  decide +kernel

/-- One nonzero evaluation along an affine line reaches the target. -/
theorem reach : ∀ a b t : F, b≠0 → a+((t-a)*b)*b=t := by
  decide +kernel

#print axioms seam
#print axioms common
#print axioms separated
#print axioms independent
#print axioms reach

end AffineLinesOnPermutedHeads
