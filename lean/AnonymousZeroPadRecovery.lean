import Mathlib.Tactic

namespace AnonymousZeroPadRecovery

variable {E : Type*} [Field E]

/-- No nonzero multiple of a twisted alphabet fits in a proper old line. -/
theorem zeroMultiplier (σ : E ≃+* E) (line : Set E) (proper : ∃ z, z ∉ line)
    (c : E) (fits : ∀ a : E, c * σ a ∈ line) : c = 0 := by
  by_contra hc
  obtain ⟨z, hz⟩ := proper
  obtain ⟨a, ha⟩ := σ.surjective (z / c)
  have h := fits a
  rw [ha, mul_div_cancel₀ z hc] at h
  exact hz h

/-- Test (X-y) and X^(K-2)(X-y) at a possibly misidentified point.
    Together they also cover a pole of the fractional linear map. -/
theorem alignment (σ : E ≃+* E) (line : Set E) (proper : ∃ z, z ∉ line)
    (u v c y : E) (coprime : u ≠ 0 ∨ v ≠ 0) (n : ℕ)
    (low : ∀ a : E, c * v^n * (u - σ y * v) * σ a ∈ line)
    (high : ∀ a : E, c * u^n * (u - σ y * v) * σ a ∈ line) :
    c = 0 ∨ (v ≠ 0 ∧ u = σ y * v) := by
  by_cases hc : c = 0
  · exact Or.inl hc
  have h : u = σ y * v := by
    apply sub_eq_zero.mp
    rcases coprime with hu | hv
    · exact (mul_eq_zero.mp (zeroMultiplier σ line proper _ high)).resolve_left
        (mul_ne_zero hc (pow_ne_zero n hu))
    · exact (mul_eq_zero.mp (zeroMultiplier σ line proper _ low)).resolve_left
        (mul_ne_zero hc (pow_ne_zero n hv))
  refine Or.inr ⟨?_, h⟩
  intro hv
  rw [hv, mul_zero] at h
  exact coprime.elim (fun hu => hu h) (fun hn => hn hv)

/-- Except at a possible pole the partial coefficient is local too. -/
theorem partialAtPoint (u v c y a g : E) (n : ℕ)
    (aligned : c = 0 ∨ (v ≠ 0 ∧ u = y * v)) (hv : v ≠ 0)
    (identity : v * g = c * u^(n+1) * a) :
    g = c * v^n * (y^(n+1) * a) := by
  apply mul_left_cancel₀ hv
  rw [identity]
  rcases aligned with hc | ⟨_, hu⟩
  · simp [hc]
  · rw [hu, mul_pow, pow_succ v n]
    ring

#print axioms zeroMultiplier
#print axioms alignment
#print axioms partialAtPoint
end AnonymousZeroPadRecovery
