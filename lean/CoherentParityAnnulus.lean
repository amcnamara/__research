import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
Scalar bounds used to transfer the small spectral weight in a middle
annulus to a statement with the full work register. All subspace and
incidence assumptions are checked separately.
-/
namespace CoherentParityAnnulus

theorem inward {m : ℕ} (a : ℕ → ℝ) (q A : ℝ) (hq : 0 ≤ q)
    (start : ∀ j ≤ m, a j ≤ A)
    (localStep : ∀ j, 1 ≤ j → j < m →
      a j ≤ q * (a (j-1) + a j + a (j+1))) :
    ∀ k j : ℕ, k ≤ j → j+k ≤ m → a j ≤ (3*q)^k*A := by
  intro k
  induction k with
  | zero =>
    intro j _ hj
    rw [pow_zero, one_mul]
    exact start _ hj
  | succ k ih =>
    intro j hj hr
    have h := localStep j (by omega) (by omega)
    have r := ih (j+1) (by omega) (by omega)
    have l := ih (j-1) (by omega) (by omega)
    have c := ih j (by omega) (by omega)
    have bound := mul_le_mul_of_nonneg_left (add_le_add (add_le_add l c) r) hq
    rw [pow_succ]
    exact h.trans (bound.trans (by apply le_of_eq; ring))

/-- The coefficient of the raw projector after one controlled pulse,
without dividing by a possibly vanishing sine. -/
theorem pulse {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U V : E →ₗ[ℝ] E) (u : ∀ x, ‖U x‖ = ‖x‖) (v : ∀ x, ‖V x‖ = ‖x‖)
    (f g : E) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ‖V f - U f + V g‖ ≤ ‖g‖ + 2*‖f + t • g‖ := by
  let h := f + t • g
  have id : V f - U f + V g = (V h - U h) + ((1-t) • V g + t • U g) := by
    simp only [h, map_add, map_smul, sub_smul, one_smul]
    abel
  rw [id]
  have h1 := norm_sub_le (V h) (U h)
  have h2 := norm_add_le ((1-t) • V g) (t • U g)
  rw [u, v] at h1
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht,
      Real.norm_of_nonneg (sub_nonneg.mpr ht'), v, u] at h2
  refine (norm_add_le _ _).trans ?_
  change _ ≤ ‖g‖ + 2*‖h‖
  linarith

theorem iterate (B : ℕ → ℝ) (D : ℝ) (step : ∀ i, B (i+1) ≤ B i + 2*D) :
    ∀ i, B i ≤ B 0 + 2*i*D := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ]
    linarith [step i]

#print axioms inward
#print axioms pulse
#print axioms iterate
end CoherentParityAnnulus
