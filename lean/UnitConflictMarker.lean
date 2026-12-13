import Mathlib.Tactic

/- The reported XOR is one on nonmembership of the marked rotation.
   At four common neighbors the two masses are 2B+2Q and 16B+Q. -/
namespace UnitConflictMarker

noncomputable def floorXor (B Q : ℕ) : ℝ :=
  (2*(B : ℝ)+2*Q) / ((2*(B : ℝ)+2*Q) + (16*(B : ℝ)+Q))

/-- The signed comparison, including heat and the full quarter of sampling error.
    B counts choices if the clone support is empty; Q counts nonempty selections. -/
theorem quarter (B Q : ℕ) (positive : 0 < B) (heat reported : ℝ)
    (warm : |heat - floorXor B Q| ≤ 1/1024)
    (sample : |reported - heat| ≤ 1/4) :
    (2^14 * B ≤ Q → 7/18 + 119/4608 ≤ reported) ∧
    (2^12 * Q ≤ B → reported ≤ 7/18 - 119/4608) ∧
    (1:ℝ)/40 < 119/4608 := by
  have pos : 0 < (B : ℝ) := by exact_mod_cast positive
  have hq : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have denom : (0:ℝ) < (2*(B : ℝ)+2*Q) + (16*(B : ℝ)+Q) := by positivity
  rcases abs_le.mp warm with ⟨wl,wh⟩
  rcases abs_le.mp sample with ⟨sl,sh⟩
  refine ⟨?_, ?_, by norm_num⟩
  · intro h
    have gap : 2^14*(B:ℝ) ≤ (Q:ℝ) := by exact_mod_cast h
    have biased : 2/3-1/1024 ≤ floorXor B Q := by
      unfold floorXor
      apply (le_div_iff₀ denom).2
      linarith
    linarith
  · intro h
    have gap : 2^12*(Q:ℝ) ≤ (B:ℝ) := by exact_mod_cast h
    have biased : floorXor B Q ≤ 1/9+1/1024 := by
      unfold floorXor
      apply (div_le_iff₀ denom).2
      linarith
    linarith

end UnitConflictMarker

#print axioms UnitConflictMarker.quarter
