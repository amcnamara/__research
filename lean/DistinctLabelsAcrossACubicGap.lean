import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace DistinctLabels

/-- Assign every distinct label one representation. A common right total
cancels, leaving just the two left totals and one gap difference. -/
theorem cubicGap {X W A K G : Type} [Fintype X] [Fintype W] [Fintype A] [Fintype K]
    (w : X → W) (a : X → A) (d : X → X → G) (l : X → X → K) (f : A → A → K → G)
    (repr : ∀ x y, w x = w y → d x y = f (a x) (a y) (l x y))
    (sidon : ∀ x y z t, x ≠ y → z ≠ t → d x y = d z t →
      (x = z ∧ y = t) ∨ (x = t ∧ y = z)) :
    Fintype.card X ^ 2 ≤ Fintype.card W *
      (Fintype.card X + 2 * Fintype.card A ^ 2 * Fintype.card K) := by
  classical
  let fiber (v : W) := {x : X // w x = v}
  let size (v : W) := Fintype.card (fiber v)
  have sizes : ∑ v, size v = Fintype.card X := by
    simp only [size, fiber, Fintype.card_subtype]
    simpa using Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ w
  let code : (Σ v, fiber v × fiber v) → X ⊕ A × A × K × Bool :=
    fun ⟨_,⟨x,_⟩,⟨y,_⟩⟩ =>
      if x = y then Sum.inl x
      else Sum.inr (a x, a y, l x y, decide (Fintype.equivFin X x < Fintype.equivFin X y))
  have inj : Function.Injective code := by
    rintro ⟨v,⟨x,hx⟩,⟨y,hy⟩⟩ ⟨u,⟨z,hz⟩,⟨t,ht⟩⟩ he
    by_cases xy : x = y <;> by_cases zt : z = t <;>
      simp [code, xy, zt] at he
    · subst y; subst t; subst z
      subst u; subst v
      rfl
    · obtain ⟨xa, ya, lk, orient⟩ := he
      have hd : d x y = d z t := by
        rw [repr x y (hx.trans hy.symm), repr z t (hz.trans ht.symm), xa, ya, lk]
      rcases sidon x y z t xy zt hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · subst u; subst v
        rfl
      · have ne := (Fintype.equivFin X).injective.ne xy
        rcases lt_or_gt_of_ne ne with h | h
        · simp [h, not_lt.mpr h.le] at orient
        · simp [h, not_lt.mpr h.le] at orient
  have count := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool] at count
  have cs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : W => (1 : ℕ)) size
  simp [sizes] at cs
  refine cs.trans (Nat.mul_le_mul_left _ ?_)
  simp only [size, pow_two]
  convert count using 1
  ac_rfl

#print axioms cubicGap
end DistinctLabels
