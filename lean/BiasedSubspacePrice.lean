import Mathlib.Tactic

open Finset

namespace BiasedSubspacePrice

/-- Sum the codimension bounds over the finitely many error levels.
    A column with error u participates at exactly the levels up to u. -/
theorem layers {α ι : Type} [Fintype ι] (I B : Finset α)
    (p : α → ℝ) (level : ι → α → ℝ) (delta : ℝ)
    (cost : ∀ j, delta * (∑ i ∈ B, level j i) ≤ ∑ i ∈ I, p i * level j i) :
    delta * (∑ i ∈ B, ∑ j, level j i) ≤ ∑ i ∈ I, p i * ∑ j, level j i := by
  simp_rw [mul_sum]
  rw [sum_comm, sum_comm (s := I)]
  exact sum_le_sum fun j _ => by simpa only [mul_sum] using cost j

/-- The projection preimage is allowed to be larger than the maximizing
    space. Its genuine omitted mass and dimension are charged together. -/
theorem subspacePrice {H b r k a ell delta mass outside w : ℝ}
    (hell : 0 ≤ ell) (hdelta : 4 * ell * delta = 1) (hd : 0 ≤ delta)
    (hcode : H ≤ r + ell * (1 + k + 2 * mass))
    (hmax : mass ≤ outside + delta * (w - r))
    (hw : w ≤ b - r + 2 + 8 * a) (hm : outside ≤ 8 * a) :
    H ≤ b / 2 + 1 + ell * (1 + k) + (16 * ell + 4) * a := by
  have h1 : mass ≤ 8 * a + delta * (b - r + 2 + 8 * a - r) :=
    hmax.trans (add_le_add hm (mul_le_mul_of_nonneg_left (sub_le_sub hw (le_refl r)) hd))
  have h2 := mul_le_mul_of_nonneg_left h1 hell
  have h3 := congrArg (fun x : ℝ => x * (b - r + 2 + 8 * a - r)) hdelta
  dsimp at h3
  linarith only [hcode, h2, h3]

/-- The information gap log₂(8/5) - h₂(1/8) is greater than 1/8. -/
theorem eighth : (2 : ℕ) * 5 ^ 8 < 7 ^ 7 := by norm_num

#print axioms layers
#print axioms subspacePrice
#print axioms eighth

end BiasedSubspacePrice
