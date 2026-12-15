import Std

namespace PermutingTernaryHeads

abbrev F := Fin 3

/-- At a rejoined cell the two equalities come from different stretches. -/
theorem joinStep : ∀ t s b c d e : F,
    let a := t - b - c
    let z := s - d - e
    (b + a = z + e ↔ s - t = d - c) ∧
    (b = a ↔ c - b = t) ∧ (z = e ↔ d - e = s) := by
  decide +kernel

/-- The two first split positions cannot both give zero differences. -/
theorem interior : ∀ u v m t : F, t ≠ 0 →
    u + t ≠ v + (m - 1)*t ∨ u + 2*t ≠ v + (m - 2)*t := by
  decide +kernel

theorem propagate : ∀ x t : F, (x+t)-x=t := by
  decide +kernel

/-- Linear span of the consecutive pairs and any one coordinate. -/
theorem pulse_span (s : Nat → F) (n i : Nat) (hi : i < n) (h : s i = 0)
    (hp : ∀ j, j+1 < n → s j + s (j+1) = 0) : ∀ j, j < n → s j = 0 := by
  have h0 : s 0 = 0 := by
    induction i with
    | zero => exact h
    | succ i ih =>
      have p := hp i hi
      rw [h] at p
      exact ih (by omega) (by simpa using p)
  intro j
  induction j with
  | zero => exact fun _ => h0
  | succ j ih =>
    intro hj
    have p := hp j hj
    rw [ih (by omega)] at p
    simpa using p

/-- Subtracting compatible words normalized to unit triple sum. -/
theorem cancel : ∀ g h k a b c : F,
    g + h + k = 1 → a + b + c = 1 →
    (g-k) - (a-c) + ((h-k) - (b-c)) = 0 := by
  decide +kernel

theorem request : ∀ q r v : F, q ≠ r → (q-r)*(q-r)*v=v := by
  decide +kernel

#print axioms joinStep
#print axioms interior
#print axioms propagate
#print axioms pulse_span
#print axioms cancel
#print axioms request

end PermutingTernaryHeads
