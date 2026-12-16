import RetainingOneSharedNoiseEnergy
import Mathlib.Algebra.Order.Ring.Abs

/- A = visible initial strings, U = nonempty visible hit patterns,
B = characters outside the visible set. The inner product for a miss
uses exactly the same Fourier vector at both ends. -/

namespace VisibleDisplacement

variable {A B U : Type*} [Fintype A] [Fintype B] [Fintype U]

theorem oneHit (g sign : A → ℚ) (σ : A ≃ A) (v : ℚ)
    (h : ∀ a, |sign a| ≤ 1) :
    -(|v| * ∑ a, (g a)^2) ≤ ∑ a, v * sign a * g a * g (σ a) := by
  rw [Finset.mul_sum]
  apply RetainingOneSharedNoiseEnergy.shift _ _ σ
  intro a
  have u : |v * sign a| ≤ |v| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg v) (h a)
  have hh := abs_le.mp u
  have i := mul_nonneg (sub_nonneg.mpr hh.2) (sq_nonneg (g a - g (σ a)))
  have j := mul_nonneg (sub_nonneg.mpr hh.1) (sq_nonneg (g a + g (σ a)))
  linarith only [i,j]

def value (g : A → ℚ) (noHit : ℚ) (v : U → ℚ)
    (sign : U → A → ℚ) (σ : U → A ≃ A) :=
  noHit * (∑ a, (g a)^2) + ∑ u, ∑ a, v u * sign u a * g a * g (σ u a)

/-- The mass can be charged once across all outside characters.
No sign restriction on any of the character weights. -/
theorem price (g : B → A → ℚ) (noHit : B → ℚ) (v : B → U → ℚ)
    (sign : U → A → ℚ) (σ : U → A ≃ A)
    (h : ∀ u a, |sign u a| ≤ 1)
    (loss : ℚ) (low : ∀ b, -loss ≤ noHit b - ∑ u, |v b u|) :
    -loss * (∑ b, ∑ a, (g b a)^2) ≤
      ∑ b, value (g b) (noHit b) (v b) sign σ := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have p := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) =>
    oneHit (g b) (sign u) (σ u) (v b u) (h u))
  rw [Finset.sum_neg_distrib, ← Finset.sum_mul] at p
  have k : 0 ≤ ∑ a, (g b a)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold value
  linarith only [p,mul_le_mul_of_nonneg_right (low b) k]

#print axioms VisibleDisplacement.price

end VisibleDisplacement
