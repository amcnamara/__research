import Std

namespace TwoSparePools

/-- Each of two right names can occur once per slot. Even demand matches both bits. -/
theorem paired (a b c d : Nat) (h : a + b ≤ 1) (h' : c + d ≤ 1)
    (first : (a + c) % 2 = 0) (second : (b + d) % 2 = 0) :
    a = c ∧ b = d ∧ a + b = c + d := by
  omega

/-- If two odd-demand lists saturate the slots, every displayed lower bound is tight. -/
theorem tight (s t real idle decoy : Nat)
    (cover : real + idle = s + t)
    (onLeft : s + decoy ≤ real) (onSpare : t ≤ idle) :
    real = s ∧ idle = t ∧ decoy = 0 := by
  omega

/-- Dividing a common demand among the two idle pools. The lower bound avoids
    truncated subtraction, even when the requested number is negative. -/
theorem quota (r b a c s red blue : Nat)
    (total : r + b = a + c + s + 2 * (red + blue)) :
    (∃ x y : Nat, x + y = s ∧ r = 2 * red + a + x ∧ b = 2 * blue + c + y)
    ↔ 2 * red + a ≤ r ∧ r ≤ 2 * red + a + s := by
  constructor
  · rintro ⟨x, y, h1, h2, h3⟩
    omega
  · intro h
    exact ⟨r - (2 * red + a), b - (2 * blue + c), by omega, by omega, by omega⟩

/-- Slot counts two at a time fix the requested colour when the common demand is zero. -/
theorem exact_red (r a k red : Nat) (request : r = a + 2 * k)
    (bound : 2 * red + a ≤ r ∧ r ≤ 2 * red + a + 0) : red = k := by
  omega

#print axioms paired
#print axioms tight
#print axioms quota
#print axioms exact_red
end TwoSparePools
