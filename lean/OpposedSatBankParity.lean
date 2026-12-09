import Std.Tactic

namespace OpposedSatBankParity

/-- A cell with even vulnerable parity has a shell index of the common bank's parity. -/
theorem even_shell (shared privateCount : Nat) (h : (shared + privateCount) % 2 = 0) :
    (min shared privateCount) % 2 = shared % 2 := by
  simp only [Nat.min_def]
  split <;> omega

/-- Opposite sections on an odd-width physical bank give an odd two-cell shell sum. -/
theorem opposite_pair (width shared left right : Nat)
    (hw : width % 2 = 1) (ha : shared ≤ width)
    (hp : (shared + left) % 2 = 0) (hq : (width - shared + right) % 2 = 0) :
    (min shared left + min (width - shared) right) % 2 = 1 := by
  have h := even_shell shared left hp
  have k := even_shell (width - shared) right hq
  omega

/-- Three opposed pairs in the locally even six-cell packet cost at least three shells
    and cannot attain the first even shell sum above the printed threshold. -/
theorem three_pairs (a b c : Nat) (ha : a % 2 = 1) (hb : b % 2 = 1) (hc : c % 2 = 1) :
    3 ≤ a + b + c ∧ (a + b + c) % 2 = 1 ∧
      (37 < a + b + c → 39 ≤ a + b + c) := by
  refine ⟨?_, ?_, ?_⟩
  · omega
  · omega
  · intro h
    omega

#print axioms even_shell
#print axioms opposite_pair
#print axioms three_pairs

end OpposedSatBankParity
