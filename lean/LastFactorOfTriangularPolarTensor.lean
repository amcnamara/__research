import Mathlib.Tactic

namespace LastFactorOfTriangularPolarTensor

variable {F : Type*} [Field F]

def inside (n : ℕ) (T : ℕ → ℕ → ℕ → F) :=
  ∀ i j k, T i j k ≠ 0 → i < j ∧ j < k ∧ k < n

def pairSpace (n : ℕ) (a : ℕ → ℕ → F) :=
  ∀ i j, a i j ≠ 0 → i < j ∧ j + 1 < n

/-- Intersecting with tensors supported on a shorter last factor gives
    exactly the same shape at that length. -/
theorem shorten {m n : ℕ} (h : m ≤ n) (T : ℕ → ℕ → ℕ → F) :
    inside m T ↔ inside n T ∧ (∀ i j k, m ≤ k → T i j k = 0) := by
  constructor
  · intro a
    refine ⟨?_, ?_⟩
    · intro i j k u
      obtain ⟨i1, j1, k1⟩ := a i j k u
      exact ⟨i1, j1, lt_of_lt_of_le k1 h⟩
    · intro i j k g
      by_contra u
      exact (not_lt.mpr g) (a i j k u).2.2
  · rintro ⟨a, b⟩ i j k u
    obtain ⟨i1, j1, _⟩ := a i j k u
    exact ⟨i1, j1, lt_of_not_ge (fun v => u (b i j k v))⟩

/-- All first factors occur as a last-coordinate slice. -/
theorem firstSupport (n : ℕ) (a : ℕ → ℕ → F) :
    pairSpace n a ↔ ∃ T, inside n T ∧ ∃ k, ∀ i j, T i j k = a i j := by
  constructor
  · intro h
    refine ⟨fun i j k => if k = n-1 then a i j else 0, ?_, n-1, by simp⟩
    intro i j k e
    by_cases h₁ : k = n-1
    · obtain ⟨p, q⟩ := h i j (by simpa [h₁] using e)
      exact ⟨p, by omega, by omega⟩
    · simp [h₁] at e
  · rintro ⟨T, t, k, a'⟩ i j e
    obtain ⟨p, q, r⟩ := t i j k (by rwa [a'])
    exact ⟨p, by omega⟩

/-- The right partner of the entire first support is just the last line. -/
theorem recoverLast (n : ℕ) (h : 3 ≤ n) (x : ℕ → F) :
    (∀ a, pairSpace n a → inside n (fun i j k => a i j * x k)) ↔
    ∀ k, x k ≠ 0 → k + 1 = n := by
  constructor
  · intro H k e
    let a : ℕ → ℕ → F := fun i j => if i = 0 ∧ j = n-2 then 1 else 0
    have p : pairSpace n a := by
      intro i j ne
      by_cases t : i = 0 ∧ j = n-2
      · omega
      · simp [a, t] at ne
    obtain ⟨_, p1, p2⟩ := H a p 0 (n-2) k (by simpa [a] using e)
    omega
  · intro t a p i j k ne
    obtain ⟨u, v⟩ := mul_ne_zero_iff.mp ne
    obtain ⟨p1, p2⟩ := p i j u
    have := t k v
    exact ⟨p1, by omega, by omega⟩

/-- Scalar entries of the tensor agree after a basis change of the
    retained pair equations and the inverse change of their duals. -/
theorem dualChange {I : Type*} [Fintype I] [DecidableEq I]
    (C D : I → I → F)
    (h : ∀ i j, ∑ k, D i k * C k j = if i = j then 1 else 0)
    (b x : I → F) :
    ∑ k, (∑ j, C k j * b j) * (∑ i, D i k * x i) = ∑ i, b i * x i := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, (∑ k, D i k * C k j) * (b j * x i) := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = b i * x i := by simp [h]

#print axioms shorten
#print axioms firstSupport
#print axioms recoverLast
#print axioms dualChange

end LastFactorOfTriangularPolarTensor
