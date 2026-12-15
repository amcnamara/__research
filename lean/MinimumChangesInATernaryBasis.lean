import Std

namespace TernaryBasis

abbrev F := Fin 3

def third (x y : F) : F := 0-(x+y)

theorem thirdZero : ∀ x y : F, x ≠ y → x = 0 ∨ y = 0 ∨ third x y = 0 := by
  decide +kernel

theorem affineStep : ∀ a b c x y u v : F, a*x+b*y=c → a*u+b*v=c →
    a * third x u + b * third y v = c := by
  decide +kernel

-- Coordinates are residuals of the unflipped basis. The pin is included in
-- allowed. Minimality excludes every tie on a flipped position, even at a
-- different point of the same affine space.
theorem unique {ι : Type} (allowed : (ι → F) → Prop) (flip : ι → Prop)
    (closed : ∀ x y, allowed x → allowed y → allowed (fun i => third (x i) (y i)))
    (kept : ∀ x, allowed x → ∀ i, ¬flip i → x i = 0)
    (minimal : ∀ x, allowed x → ∀ i, flip i → x i ≠ 0)
    {x y} (hx : allowed x) (hy : allowed y) : x = y := by
  funext i
  by_cases f : flip i
  · apply Classical.byContradiction
    intro d
    rcases thirdZero (x i) (y i) d with h|h|h
    · exact minimal x hx i f h
    · exact minimal y hy i f h
    · exact minimal _ (closed x y hx hy) i f h
  · exact (kept x hx i f).trans (kept y hy i f).symm

-- Two nonzero changes, neither meeting the request alone, meet it jointly.
theorem joinOpposite : ∀ t x y : F, t ≠ 0 → x ≠ 0 → y ≠ 0 →
    x ≠ t → y ≠ t → x+y=t := by
  decide +kernel

-- The obstruction uses the local principal block of the three-sheet lift.
theorem sparse : ∀ w : F, w ≠ 0 →
    let x : F := w
    let y : F := 2*w
    let z : F := 2*w
    2*x + 2*y = 0 ∧ 2*y+z=0 ∧ x+y+2*z ≠ 0 ∧ y + 2*z = 0 := by
  decide +kernel

#print axioms thirdZero
#print axioms affineStep
#print axioms unique
#print axioms joinOpposite
#print axioms sparse

end TernaryBasis
