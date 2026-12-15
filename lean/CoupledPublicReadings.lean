import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! One degree of lost depth for passing a linear form through a sequence.
    A and e act on the already-formed quotient by all preceding symbols. -/
namespace CoupledPublicReadings

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Pass e through A. Exactness of e is retained up to the old bound.
This is the induction invariant for the next symbol in the sequence. -/
theorem keepLetter (H : ℤ → Submodule K V) (A e : V →ₗ[K] V) (a b : ℤ)
    (ha : 2 ≤ a)
    (neg : ∀ i, i < 0 → H i = ⊥)
    (step : ∀ i x, x ∈ H i → A x ∈ H (i+a))
    (letter : ∀ i x, x ∈ H i → e x ∈ H (i+1))
    (aa : ∀ x, A (A x) = 0) (ee : ∀ x, e (e x) = 0)
    (comm : ∀ x, A (e x) = e (A x))
    (depthL : ∀ i, i < b → ∀ x ∈ H i, e x = 0 → ∃ y ∈ H (i-1), e y = x)
    (depthA : ∀ i, i < b → ∀ x ∈ H i, A x = 0 → ∃ y ∈ H (i-a), A y = x)
    (i : ℤ) (hi : i < b) (x : V) (hx : x ∈ H i)
    (cycle : ∃ v ∈ H (i+1-a), A v = e x) :
    ∃ y ∈ H (i-a), ∃ z ∈ H (i-1), x = A y + e z := by
  by_cases hn : i < 0
  · rw [neg _ hn] at hx
    refine ⟨0, (H _).zero_mem, 0, (H _).zero_mem, ?_⟩
    rw [map_zero, map_zero, add_zero]
    exact hx
  obtain ⟨v,hv,hAv⟩ := cycle
  have hz : A (e v) = 0 := by rw [comm, hAv, ee]
  obtain ⟨w,hw,hw'⟩ := depthA _ (by show i+1-a+1 < b; omega) _ (letter _ _ hv) hz
  obtain ⟨y,_,z,hz',hv'⟩ := keepLetter H A e a b ha neg step letter aa ee comm
    depthL depthA (i+1-a) (by omega) v hv ⟨w,hw,hw'⟩
  rw [hv',map_add,aa,zero_add,comm] at hAv
  rw [show i+1-a-1 = i-a by omega] at hz'
  have hmem : A z ∈ H i := by simpa only [sub_add_cancel] using step _ _ hz'
  obtain ⟨u,hu,hu'⟩ := depthL i hi _ ((H i).sub_mem hx hmem)
    (by rw [map_sub, hAv, sub_self])
  exact ⟨z,hz',u,hu,by rw [hu', add_sub_cancel]⟩
termination_by (i+1).toNat
decreasing_by omega

/-- The reverse order costs one degree for A, even when e is only
exact below the specified bound, as happens after other symbols. -/
theorem loseOne (H : ℤ → Submodule K V) (A e : V →ₗ[K] V) (a b : ℤ)
    (ha : 2 ≤ a)
    (neg : ∀ i, i < 0 → H i = ⊥)
    (step : ∀ i x, x ∈ H i → A x ∈ H (i+a))
    (letter : ∀ i x, x ∈ H i → e x ∈ H (i+1))
    (aa : ∀ x, A (A x) = 0) (ee : ∀ x, e (e x) = 0)
    (comm : ∀ x, A (e x) = e (A x))
    (depthL : ∀ i, i < b → ∀ x ∈ H i, e x = 0 → ∃ y ∈ H (i-1), e y = x)
    (depthA : ∀ i, i < b → ∀ x ∈ H i, A x = 0 → ∃ y ∈ H (i-a), A y = x)
    (i : ℤ) (hi : i+1 < b) (x : V) (hx : x ∈ H i)
    (cycle : ∃ v ∈ H (i+a-1), e v = A x) :
    ∃ y ∈ H (i-a), ∃ z ∈ H (i-1), x = A y + e z := by
  obtain ⟨v,_,hv⟩ := cycle
  have hz : A (e x) = 0 := by rw [comm, ← hv, ee]
  exact keepLetter H A e a b ha neg step letter aa ee comm depthL depthA
    i (by omega) x hx (depthA _ hi _ (letter _ _ hx) hz)

#print axioms keepLetter
#print axioms loseOne
end CoupledPublicReadings
