import Mathlib.Tactic

namespace HornCornersAfterMeasuredSpan

variable {I : Type*} [DecidableEq I] {F : Type*} [Field F]

def flip (z : I → Bool) (i : I) : I → Bool :=
  fun j => if j = i then !(z j) else z j

omit [DecidableEq I] in
noncomputable def corner (S : Set I) (b z : I → Bool) : F := by
  classical
  exact if ∀ j ∈ S, z j = b j then 1 else 0

/-- The two literal mismatches of a ternary Horn corner prevent it
    from being hit at the center or after one flip. -/
theorem twoMismatch (S : Set I) (b z : I → Bool) (i j : I) (hi : i ∈ S)
    (hj : j ∈ S) (ne : i ≠ j) (di : z i ≠ b i) (dj : z j ≠ b j) (k : I) :
    corner (F := F) S b (flip z k) = corner S b z := by
  classical
  have hz : ¬∀ a ∈ S, z a = b a := fun t => di (t i hi)
  have hf : ¬∀ a ∈ S, flip z k a = b a := by
    intro t
    by_cases h : k = i
    · exact dj (by simpa [flip, h, ne.symm] using t j hj)
    · exact di (by simpa [flip, Ne.symm h] using t i hi)
  simp [corner, hf, hz]

/-- A forbidden corner with at most one mismatch supplies a first
    difference at a position of its own scope. -/
theorem detects (S : Set I) (b z : I → Bool) (i : I) (hi : i ∈ S)
    (matchRest : ∀ j ∈ S, j ≠ i → z j = b j) :
    corner (F := F) S b (flip z i) ≠ corner S b z := by
  classical
  by_cases h : z i = b i
  · have hz : ∀ j ∈ S, z j = b j := by
      intro j hj
      by_cases e : j = i
      · exact e ▸ h
      · exact matchRest j hj e
    have hf : ¬∀ j ∈ S, flip z i j = b j := by
      intro hf
      simpa [flip, h] using hf i hi
    unfold corner
    rw [if_neg hf, if_pos hz]
    exact zero_ne_one
  · have hz : ¬∀ j ∈ S, z j = b j := fun eq => h (eq i hi)
    have hf : ∀ j ∈ S, flip z i j = b j := by
      intro j hj
      by_cases e : j = i
      · subst j
        cases a : z i <;> cases t : b i <;> simp_all [flip]
      · simpa [flip, e] using matchRest j hj e
    unfold corner
    rw [if_pos hf, if_neg hz]
    exact one_ne_zero

/-- Given silence outside the first neighborhood, every bad new
    corner touches it. Thus its entire triple lies in the second. -/
theorem touches (z b : I → Bool) (G : Set ((I → Bool) → F)) (S N : Set I)
    (silent : ∀ f ∈ G, ∀ i ∉ N, f (flip z i) = f z)
    (member : corner S b ∈ Submodule.span F G)
    (bad : ∃ i ∈ S, ∀ j ∈ S, j ≠ i → z j = b j) :
    ∃ i ∈ S, i ∈ N := by
  obtain ⟨i, hi, t⟩ := bad
  refine ⟨i, hi, ?_⟩
  by_contra h
  apply detects (F := F) S b z i hi t
  have hk : ∀ f ∈ Submodule.span F G, f (flip z i) = f z := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f e => exact silent f e i h
    | zero => rfl
    | add f g _ _ u v => simp [u, v]
    | smul a f _ u => simp [u]
  exact hk _ member

#print axioms twoMismatch
#print axioms detects
#print axioms touches

end HornCornersAfterMeasuredSpan
