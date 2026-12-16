import Mathlib.Tactic

/-! Select a deletion after all the public answers at one header.
Along a genuine path the reply arrays can depend on preceding losses. -/
namespace CommonHeaderProducts
open Finset
variable {I J : Type*} [Fintype I] [Fintype J]

/-- The columns of a single table are candidates, not separate distributions
of the reader. The only bound needed is their summed squared correlation. -/
theorem deletion [Nonempty J] (w : I → ℝ) (r : I → J → ℝ)
    (hw : ∀ i, 0 ≤ w i) (row : ∀ i, ∑ j, (r i j)^2 ≤ 1) :
    ∃ j, (Fintype.card J : ℝ) * (∑ i, w i * (r i j)^2) ≤ ∑ i, w i := by
  let cost j := ∑ i, w i * (r i j)^2
  obtain ⟨j, _, light⟩ := exists_min_image univ cost univ_nonempty
  refine ⟨j, ?_⟩
  calc
    _ = ∑ _b : J, cost j := by simp [cost]
    _ ≤ ∑ b, cost b := sum_le_sum light
    _ = ∑ i, w i * ∑ b, (r i b)^2 := by
      simp only [cost, mul_sum]
      rw [sum_comm]
    _ ≤ _ := sum_le_sum fun i _ => by
      simpa using mul_le_mul_of_nonneg_left (row i) (hw i)

/-- The charges apply to the actual path of missed prefixes, even when
restarts see all earlier true labels. -/
theorem mass (m : ℝ) (hm : 0 ≤ m) (c : ℕ → I → ℝ) (h : ℕ)
    (light : ∀ k < h, m * (∑ i, ∏ j ∈ range (k+1), (c j i)^2)
      ≤ ∑ i, ∏ j ∈ range k, (c j i)^2) :
    m^h * (∑ i, ∏ j ∈ range h, (c j i)^2) ≤ Fintype.card I := by
  induction h with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (light k (by omega)) (pow_nonneg hm _)).trans
      (ih fun j hj => light j (by omega))

theorem miss (m : ℝ) (hm : 0 ≤ m) (c : ℕ → I → ℝ) (h : ℕ)
    (light : ∀ k < h, m * (∑ i, ∏ j ∈ range (k+1), (c j i)^2)
      ≤ ∑ i, ∏ j ∈ range k, (c j i)^2)
    (δ : ℝ) (enough : (Fintype.card I : ℝ) < (m*δ^2)^h) (i : I) :
    ∃ j < h, (c j i)^2 < δ^2 := by
  by_contra! bad
  have lower : (δ^2)^h ≤ ∏ j ∈ range h, (c j i)^2 := by
    simpa using prod_le_prod (s := range h) (f := fun _ => δ^2)
      (g := fun j => (c j i)^2) (fun _ _ => sq_nonneg _) (fun j hj => bad j (mem_range.mp hj))
  have upper := single_le_sum (s := univ) (f := fun k => ∏ j ∈ range h, (c j k)^2)
    (fun _ _ => prod_nonneg fun _ _ => sq_nonneg _) (mem_univ i)
  rw [mul_pow] at enough
  exact (not_lt.mpr <| (mul_le_mul_of_nonneg_left (lower.trans upper)
    (pow_nonneg hm h)).trans (mass m hm c h light)) enough

/-- The four-term sum on a pair of input bits when the two linear signs
are x and y. Each extra pair multiplies squared correlation by one fourth. -/
theorem bentPair (x y : ℝ) (hx : x^2 = 1) (hy : y^2 = 1) :
    ((1+x+y-x*y)/4)^2 = 1/4 := by
  linear_combination ((1-y)^2/16)*hx + ((1-x)/8)*hy

#print axioms deletion
#print axioms mass
#print axioms miss
#print axioms bentPair
end CommonHeaderProducts
