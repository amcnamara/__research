import Std

namespace UnaryMeasuredPlanarPassage

/-- Counting the edges with zero, one and two chosen ends in a cubic graph. -/
theorem cubic_price (a b c s : Int) (degree : b + 2*c = 3*s) :
    2*s+a = a+b+c-s+c := by omega

/-- The preceding prefix is strictly below the cutoff and the next step is at most five.
    Between zero and four one-unit edge alignments then realize the strict threshold. -/
theorem align_edges (base cutoff step : Int)
    (before : base < cutoff) (after : cutoff ≤ base+5*step) :
    ∃ h : Int, 0 ≤ h ∧ h ≤ 4 ∧ base+h*step < cutoff ∧ cutoff ≤ base+h*step+step := by
  by_cases h0 : cutoff ≤ base+step
  · exact ⟨0, by decide, by decide, by simpa using before, by simpa using h0⟩
  by_cases h1 : cutoff ≤ base+2*step
  · exact ⟨1, by decide, by decide, by simp; omega, by simp; omega⟩
  by_cases h2 : cutoff ≤ base+3*step
  · exact ⟨2, by decide, by decide, by omega, by omega⟩
  by_cases h3 : cutoff ≤ base+4*step
  · exact ⟨3, by decide, by decide, by omega, by omega⟩
  exact ⟨4, by decide, by decide, by omega, by omega⟩

/-- Any passing full word keeps enough vertices after charging one deletion per internal edge. -/
theorem independent_readout (base k chosen internal kept : Int) (scale actual cutoff : Int)
    (positive : 0 < scale) (cost : scale*(base-chosen+internal) ≤ actual)
    (calibrated : cutoff ≤ scale*(base-k+1)) (passes : actual < cutoff)
    (deletions : chosen-internal ≤ kept) : k ≤ kept := by
  have strict : scale*(base-chosen+internal) < scale*(base-k+1) := by omega
  have below := Int.lt_of_mul_lt_mul_left strict (Int.le_of_lt positive)
  omega

#print axioms cubic_price
#print axioms align_edges
#print axioms independent_readout
end UnaryMeasuredPlanarPassage
