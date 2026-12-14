import Mathlib.Tactic

namespace PrivateComponentsOfScatteredDemandWords

/-- The owner of a private adjustment is a measured component. Its true
    block t is used in the proof only. The local test can ignore t. -/
theorem patchLocal {I R C B F : Type*} [Field F] [Fintype R]
    (s : I → C) (t : C → B) (owner : R → C)
    (a : R → I → F) (privateSupport : ∀ j i, a j i ≠ 0 → owner j = s i)
    (b x : I → F) (active : B → Prop)
    (w : R → F) (full : ∀ i, active (t (s i)) → b i ≠ 0)
    (old : ∀ i, x i = b i + ∑ j, w j * a j i)
    (pick : C → R → F)
    (ok : ∀ c, (∃ u : R → F, ∀ i, s i = c → x i + ∑ j, u j * a j i ≠ 0) →
        ∀ i, s i = c → x i + ∑ j, pick c j * a j i ≠ 0) :
    ∀ i, active (t (s i)) → x i + ∑ j, pick (owner j) j * a j i ≠ 0 := by
  intro i ha
  have legal : ∃ u : R → F, ∀ k, s k = s i → x k + ∑ j, u j * a j k ≠ 0 := by
    refine ⟨fun j => -w j, ?_⟩
    intro k hk
    have hb := full k (by rw [hk]; exact ha)
    rw [old k]
    simp only [neg_mul, Finset.sum_neg_distrib, add_neg_cancel_right]
    exact hb
  have e : (∑ j, pick (owner j) j * a j i) = ∑ j, pick (s i) j * a j i := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : a j i = 0
    · simp only [h, mul_zero]
    · rw [privateSupport j i h]
  rw [e]
  exact ok (s i) legal i rfl

/-- A systematic row of a direct sum stays inside its pivot block.
    Restricting a row to this block preserves all information symbols. -/
theorem pivotBlock {I R B F : Type*} [Field F] [DecidableEq B]
    (block : I → B) (pivot : R → I)
    (L : Submodule F (I → F))
    (unique : ∀ x ∈ L, ∀ y ∈ L, (∀ j, x (pivot j) = y (pivot j)) → x = y)
    (closed : ∀ x ∈ L, ∀ b, (fun i => if block i = b then x i else 0) ∈ L)
    (j : R) (x : I → F) (hx : x ∈ L)
    (single : ∀ k, k ≠ j → x (pivot k) = 0) :
    ∀ i, x i ≠ 0 → block i = block (pivot j) := by
  have h := closed x hx (block (pivot j))
  have e := unique x hx _ h (by
    intro k
    by_cases hk : k = j
    · simp [hk]
    · simp [single k hk])
  intro i hi
  by_contra hn
  apply hi
  simpa only [if_neg hn] using congrFun e i

#print axioms patchLocal
#print axioms pivotBlock

end PrivateComponentsOfScatteredDemandWords
