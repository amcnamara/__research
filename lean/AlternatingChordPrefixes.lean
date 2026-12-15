import Std

namespace AlternatingChordPrefixes

abbrev F := Fin 3

-- A pair of opposite visits. The sum of the increments strictly between
-- them is the signed interlacement row applied to all opening increments.
theorem endpoints : ∀ p d k : F,
    let q := p + d + k
    q + (q-d) = (p+(p+d)) + 2*k := by
  decide +kernel

theorem pulse : ∀ p z : F,
    let d := p+z
    p+(p+d) = z := by
  decide +kernel

theorem closes : ∀ q d : F, q+(q-d)=0 ↔ q+d=0 := by
  decide +kernel

theorem scale : ∀ a b r : F, a ≠ b →
    let s := (a-b)*r
    s*a-s*b=r := by
  decide +kernel

-- A zero interlacement row at an active chord forces both endpoint
-- tests, hence the departing sign is determined at every visit.
theorem step : ∀ x d y q k : F, y=x+d →
    q+(q-d)=x+y+2*k → (x+y=0 ∨ q+(q-d)=0) →
    (d=0 ∨ k=0) → x=0 → y=0 := by
  decide +kernel

theorem allZero (path : Nat → F)
    (start : path 0 = 0)
    (propagate : ∀ i : Nat, path i = 0 → path (i+1) = 0) :
    ∀ i : Nat, path i = 0 := by
  intro i
  induction i with
  | zero => exact start
  | succ i ih => exact propagate i ih

-- A certificate after the unitriangular substitution. The equations
-- are imposed at the changed visits only.
theorem certificate {I : Type} (z w : I → F) :
    (∀ i, z i = 0 ∨ w i = 0) ↔
    ∃ changed : I → Prop, (∀ i, ¬changed i → z i = 0) ∧
      (∀ i, changed i → w i = 0) := by
  constructor
  · intro h
    refine ⟨fun i => z i ≠ 0, ?_, ?_⟩
    · intro i hi
      exact Classical.byContradiction hi
    · intro i hi
      exact (h i).resolve_left hi
  · rintro ⟨P, h, k⟩ i
    by_cases t : P i
    · exact Or.inr (k i t)
    · exact Or.inl (h i t)

#print axioms endpoints
#print axioms pulse
#print axioms closes
#print axioms scale
#print axioms step
#print axioms allZero
#print axioms certificate

end AlternatingChordPrefixes
