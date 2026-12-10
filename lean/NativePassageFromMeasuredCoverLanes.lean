import MeasuredCoverChoice

namespace NativePassageFromMeasuredCoverLanes

/-- Even total residual falsity transfers the observed parity to both mixed banks. -/
theorem mixed_bank_minimum (p i j : Nat) (balanced : (i + j) % 2 = 0) :
    p + i % 2 ≤ min (p + i) (p + j) := by
  omega

/-- Nested forced pairs already cost p in each bank. One remaining false site
at the smaller endpoint can increase the sum by at most one. -/
theorem ordinary_edge_attains (p a b : Nat) (left : p ≤ a) (right : p ≤ b)
    (one_more : a + b ≤ 2 * p + 1) : min a b = p := by
  omega

/-- After crossing the rational cutoff by less than five units, at most
three switchable padding bundles put the lower score strictly below it. -/
theorem strict_padding (units cutoff step : Int)
    (crossed : cutoff ≤ units) (overshoot : units - cutoff < 5 * step) :
    ∃ z : Int, 1 ≤ z ∧ z ≤ 3 ∧ units - 2 * step * z < cutoff ∧
        cutoff ≤ units - 2 * step * z + 2 * step := by
  by_cases one : units - 2 * step < cutoff
  · exact ⟨1, by omega, by omega, by omega, by omega⟩
  by_cases two : units - 4 * step < cutoff
  · exact ⟨2, by omega, by omega, by omega, by omega⟩
  exact ⟨3, by omega, by omega, by omega, by omega⟩

/-- This implication permits a nonminimizing assignment of pivots and private names. -/
theorem any_passing_word (q triples singles base scale observed cutoff : Nat)
    (incidence : 3 * q ≤ 3 * triples + singles)
    (odd_demands : (triples + singles) % 2 = q % 2)
    (measured_floor : scale * (base + 2 * (triples + singles)) ≤ observed)
    (calibration : cutoff ≤ scale * (base + 2 * q + 2)) (passes : observed < cutoff) :
    triples = q ∧ singles = 0 := by
  rcases MeasuredCoverChoice.weighted_gap q triples singles incidence odd_demands with h | h
  · exact h
  have gap : base + 2 * q + 2 ≤ base + 2 * (triples + singles) := by omega
  exact False.elim (Nat.not_lt_of_ge
    (Nat.le_trans calibration (Nat.le_trans (Nat.mul_le_mul_left scale gap) measured_floor)) passes)

#print axioms mixed_bank_minimum
#print axioms ordinary_edge_attains
#print axioms strict_padding
#print axioms any_passing_word
end NativePassageFromMeasuredCoverLanes
