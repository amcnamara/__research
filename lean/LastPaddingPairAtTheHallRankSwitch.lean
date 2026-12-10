import Std.Tactic

namespace LastPaddingPairAtTheHallRankSwitch

/-- If one padding pair is omitted, the current exact report uses all four terminals. -/
theorem omitted_pair_forces_four (p used terminals : Nat)
    (unused : used + 1 ≤ p) (size : used + terminals = p + 3)
    (available : terminals ≤ 4) : terminals = 4 ∧ used + 1 = p := by omega

/-- With g untouched pairs, the two possible stopping cases give at least 2+2g hits. -/
theorem choose_core_edge (r₀ r₁ c₀ c₁ g h₀₀ h₀₁ h₁₀ h₁₁ : Nat)
    (hits : 2 + 2*g ≤ h₀₀ + h₀₁ + h₁₀ + h₁₁) :
    let p := r₀+r₁+c₀+c₁+g
    p+1 ≤ 2*(r₀+c₀+h₀₀) ∨ p+1 ≤ 2*(r₀+c₁+h₀₁) ∨
    p+1 ≤ 2*(r₁+c₀+h₁₀) ∨ p+1 ≤ 2*(r₁+c₁+h₁₁) := by
  dsimp
  omega

/-- Count the first run, paid pairs, the raw core hit, both groups, the forced
omission change and all g final fresh pairs exactly once. -/
theorem floor_three_halves (n p paid g a b hit runs : Nat)
    (side : n = p + 2) (account : p = paid + g)
    (choice : p + 1 ≤ 2*(a+b+hit))
    (changes : 1 + paid + hit + a + b + 1 + g ≤ runs) : 3*n/2 ≤ runs := by omega

theorem crossed_gate_level (n k : Nat) (side : 3*n = 2*(2^k+1)) :
    2^k < 3*n/2 := by omega

end LastPaddingPairAtTheHallRankSwitch

#print axioms LastPaddingPairAtTheHallRankSwitch.omitted_pair_forces_four
#print axioms LastPaddingPairAtTheHallRankSwitch.choose_core_edge
#print axioms LastPaddingPairAtTheHallRankSwitch.floor_three_halves
#print axioms LastPaddingPairAtTheHallRankSwitch.crossed_gate_level
