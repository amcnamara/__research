import PairedReachedSyndromes

/-! The support of the first address with a singleton pad displacement.
The hypotheses about the normalization cost and equality are on actual words. -/
namespace TwoReleasedPrismRows
open ShortParity PairedReachedSyndromes

variable {n m : Nat}

def zeros (i j : Fin m) (s : Mask m) :=
  ∀ k, k ≠ i → k ≠ j → s k = false

def both (i j : Fin m) : Mask m := fun k => decide (k = i ∨ k = j)

theorem twoPossibilities (i j : Fin m) (s : Mask m) (hz : zeros i j s)
    (same : s i = s j) :
    s = emptyMask ∨ s = both i j := by
  cases e : s i with
  | false =>
    left
    funext k
    by_cases a : k = i
    · subst k; exact e
    by_cases b : k = j
    · subst k; exact same.symm.trans e
    exact hz k a b
  | true =>
    right
    funext k
    by_cases a : k = i
    · subst k; simp [both, e]
    by_cases b : k = j
    · subst k; simp [both, same.symm.trans e]
    simp [both, a, b, hz k a b]

/-- The mate need not obey the zero pins imposed on the first address. -/
theorem support (M : Mask n → Mask m) (linear : ∀ x y, M (sx x y) = sx (M x) (M y))
    (i j : Fin m) (pad : Fin n) (t : Nat) (pos : 1 ≤ t) (yes : Prop)
    (tied : ∀ x, zeros i j (M x) → M x i = M x j)
    (sound : ∀ x, M x = both i j → weight x ≤ t → yes)
    (slack : yes → ∃ x, M x = both i j ∧ weight x + 1 ≤ t)
    (s : Mask m) :
    (zeros i j s ∧ reached M t s ∧ reached M t (sx s (M (unitMask pad)))) ↔
    s = emptyMask ∨ (s = both i j ∧ yes) := by
  constructor
  · rintro ⟨pin, ⟨x, bound, rfl⟩, _⟩
    rcases twoPossibilities i j _ pin (tied x pin) with h | h
    · exact Or.inl h
    exact Or.inr ⟨h, sound x h bound⟩
  · rintro (rfl | ⟨rfl, ok⟩)
    · have zero := linear emptyMask emptyMask
      rw [sx_self, sx_self] at zero
      refine ⟨fun _ _ _ => rfl, ⟨emptyMask, by simp, zero⟩, ?_⟩
      rw [empty_sx]
      exact ⟨unitMask pad, by simpa using pos, rfl⟩
    · obtain ⟨x, hx, cost⟩ := slack ok
      refine ⟨fun k h₁ h₂ => by simp [both, h₁, h₂], ⟨x, by omega, hx⟩,
        sx x (unitMask pad), ?_, by rw [linear, hx]⟩
      exact Nat.le_trans (weight_sx x (unitMask pad)) (by simpa using cost)

theorem distinct (i j : Fin m) : both i j ≠ emptyMask := by
  intro eq
  have bad := congrFun eq i
  simp [both, emptyMask] at bad

/-- If two distributions are within e of 0 and 1/2, respectively,
the first assigns less than a quarter to the second address and
the other more than a quarter, provided 4e is below the common denominator. -/
theorem threshold (d e p q : Nat) (strict : 4*e < d)
    (lo : p ≤ e) (hi : d ≤ 2*q + 2*e) : 4*p < d ∧ d < 4*q := by
  omega

#print axioms twoPossibilities
#print axioms support
#print axioms distinct
#print axioms threshold

end TwoReleasedPrismRows
