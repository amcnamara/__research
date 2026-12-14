import Mathlib.Tactic

namespace ScatteredOldCoverLift

variable {F G I J : Type*} [Field F] [Field G]

/-- The local enumeration need not know the signs of the true
    representative, only the private space and the measured vector. -/
theorem fullRepresentative (A : Submodule F (I → F))
    (x b : I → F) (c : F) (hc : c ≠ 0)
    (full : ∀ i, b i ≠ 0) (h : x - c • b ∈ A) :
    ∃ y ∈ A, ∀ i, x i + y i ≠ 0 := by
  refine ⟨-(x - c • b), A.neg_mem h, ?_⟩
  intro i
  simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : x i + -(x i - c * b i) = c * b i := by ring
  rw [e]
  exact mul_ne_zero hc (full i)

/-- A free coordinate may be assigned to a different block in each arm.
    On every other coordinate the two recovered owner maps agree. -/
theorem coverage (X Y : I → Prop) (trueOwner left right : I → J)
    (a : J → F) (b : J → G) (u : I → F) (v : I → G)
    (active : ∀ j, a j ≠ 0 ∨ b j ≠ 0)
    (hx : ∀ i, ¬ X i → left i = trueOwner i)
    (hy : ∀ i, ¬ Y i → right i = trueOwner i)
    (l : ∀ i, X i ∨ a (left i) ≠ 0 → u i ≠ 0)
    (r : ∀ i, Y i ∨ b (right i) ≠ 0 → v i ≠ 0) :
    ∀ i, u i ≠ 0 ∨ v i ≠ 0 := by
  intro i
  by_cases h : X i
  · exact Or.inl (l i (Or.inl h))
  by_cases h' : Y i
  · exact Or.inr (r i (Or.inl h'))
  rcases active (trueOwner i) with ha | hb
  · rw [← hx i h] at ha
    exact Or.inl (l i (Or.inr ha))
  · rw [← hy i h'] at hb
    exact Or.inr (r i (Or.inr hb))

#print axioms fullRepresentative
#print axioms coverage
end ScatteredOldCoverLift
