import Mathlib.Tactic

namespace ShortPivotsOfAScatteredGraphicKernel

/-- Use coordinates in the basis of the old symbols independently exposed
    by the pivot blocks. A short difference detects both class and scale. -/
theorem uniqueFactor {B F : Type*} [Field F] [DecidableEq B]
    (u v : B) (a b t : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    (∀ j, (if u = j then a else 0) = t * (if v = j then b else 0)) ↔
      u = v ∧ t = a / b := by
  constructor
  · intro h
    have e : u = v := by
      by_contra hne
      have hz := h u
      simp [Ne.symm hne, ha] at hz
    refine ⟨e, (eq_div_iff hb).mpr ?_⟩
    simpa [e] using (h v).symm
  · rintro ⟨rfl, rfl⟩ j
    by_cases hj : u = j
    · simp [hj, hb]
    · simp [hj]

/-- Replacing each long pivot row by its measured multiple of the class
    leader preserves the complete value of this independent old symbol. -/
theorem oneLeader {I B F : Type*} [Field F] [DecidableEq B] [Fintype I]
    (owner : I → B) (coef w : I → F)
    (r : B → I) (good : ∀ b, owner (r b) = b ∧ coef (r b) ≠ 0)
    (b : B) :
    coef (r b) * (∑ i, if owner i = b then
      (coef i / coef (r b)) * w i else 0) =
    ∑ i, if owner i = b then coef i * w i else 0 := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : owner i = b
  · simp only [if_pos hi]
    have hb := (good b).2
    field_simp
  · simp [hi]

/-- Once the remaining private pivots are zero, any representative with
    a given old value agrees on the entire block. -/
theorem sameProfile {V F : Type*} [Field F] [AddCommGroup V] [Module F V]
    (L : Submodule F V) (old : V →ₗ[F] F)
    (unique : ∀ x ∈ L, old x = 0 → x = 0)
    (x b : V) (hx : x ∈ L) (hb : b ∈ L) (one : old b = 1) :
    x = old x • b := by
  apply sub_eq_zero.mp
  apply unique _ (L.sub_mem hx (L.smul_mem (old x) hb))
  simp [one]

/-- A shifted component loses at most the reserve outside the tail. -/
theorem elevenBlocks {B reserve wt count : ℕ}
    (hb : 100 ≤ B) (hr : 100 * reserve ≤ B + 100)
    (he : B ≤ 2 * (wt + reserve)) (hc : 11 ≤ count) :
    B < count * wt := by
  have h := Nat.mul_le_mul_right wt hc
  omega

#print axioms uniqueFactor
#print axioms oneLeader
#print axioms sameProfile
#print axioms elevenBlocks
end ShortPivotsOfAScatteredGraphicKernel
