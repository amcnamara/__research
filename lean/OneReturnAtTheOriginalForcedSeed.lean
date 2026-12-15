import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Changing only the mask supplied to the preparation. The seed still
has its original forced weight on returning a verified coefficient. -/
namespace OneReturnAtTheOriginalForcedSeed
open Finset
noncomputable section

variable {I M X : Type}
def coef (H : Finset M) (w g : M → ℝ) (phase : M → X → ℝ) (x : X) : ℝ :=
  ∑ h ∈ H, w h * g h * phase h x

def score (H : Finset M) (w g t : M → ℝ) : ℝ :=
  ∑ h ∈ H, w h * g h * t h

/-- On a flexible mask the affine hull admits an involutory sign toggle. -/
theorem flex (A : Finset X) (c : X → ℝ)
    (swap : ∃ f : X → X, ∀ a ∈ A, f a ∈ A ∧ f (f a) = a ∧ c (f a) = -c a) :
    (∑ a ∈ A, c a) = 0 := by
  obtain ⟨f, s⟩ := swap
  have e : (∑ a ∈ A, c a) = ∑ a ∈ A, -c a := by
    refine sum_bij (fun a _ => f a) (fun a ha => (s a ha).1) ?_ ?_ ?_
    · intro a ha b hb h
      simpa only [(s a ha).2.1, (s b hb).2.1] using congrArg f h
    · intro a ha
      exact ⟨f a, (s a ha).1, (s a ha).2.1⟩
    · intro a ha
      rw [(s a ha).2.2, neg_neg]
  rw [sum_neg_distrib] at e
  linarith

/-- The target t vanishes on flexible masks, leaving their responses g arbitrary. -/
theorem identity (H : Finset M) (w g t : M → ℝ) (A : Finset X)
    (phase : M → X → ℝ) (p : ℝ) (size : p * A.card = 1)
    (law : ∀ h ∈ H, (∀ a ∈ A, phase h a = t h) ∨
      (t h = 0 ∧ ∃ f : X → X, ∀ a ∈ A, f a ∈ A ∧ f (f a) = a ∧
          phase h (f a) = -phase h a)) :
    score H w g t = p * ∑ a ∈ A, coef H w g phase a := by
  unfold score coef
  rw [sum_comm (s := A), mul_sum]
  apply sum_congr rfl
  intro h hh
  rw [← mul_sum]
  rcases law h hh with eq|⟨ht, fl⟩
  · rw [sum_congr rfl eq, sum_const, nsmul_eq_mul]
    calc
      _ = (p * A.card) * (w h * g h * t h) := by rw [size, one_mul]
      _ = _ := by ring
  · rw [ht, flex A (phase h) fl]
    ring

theorem one (A : Finset X) (p : ℝ) (f : X → ℝ) (size : p * A.card = 1) :
    (p * (∑ a ∈ A, f a))^2 ≤ p * ∑ a ∈ A, (f a)^2 := by
  have cs := sum_mul_sq_le_sq_mul_sq A (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left cs (sq_nonneg p)).trans_eq ?_
  rw [← mul_assoc, pow_two, mul_assoc p p, size, mul_one]

/-- No absolute values on the signed contributions. The number P is the
total forcing probability on all seeds, not only on the retained set S. -/
theorem original (S : Finset I) (w p : I → ℝ)
    (A : I → Finset X) (f : I → X → ℝ) (a : I → ℝ) (c P : ℝ)
    (nonneg : 0 ≤ c * P) (weights : ∀ i ∈ S, 0 ≤ w i)
    (size : ∀ i ∈ S, p i * (A i).card = 1)
    (eq : ∀ i ∈ S, a i = p i * ∑ x ∈ A i, f i x)
    (signal : c * P ≤ ∑ i ∈ S, w i * a i) :
    (c * P)^2 ≤ (∑ i ∈ S, w i) *
      ∑ i ∈ S, w i * (p i * ∑ x ∈ A i, (f i x)^2) := by
  let b (i : I) := Real.sqrt (w i)
  have hs : ∀ i ∈ S, b i ^ 2 = w i := fun i hi => Real.sq_sqrt (weights i hi)
  have prod : ∀ i ∈ S, b i * (b i * a i) = w i * a i := by
    intro i hi
    rw [← mul_assoc, ← pow_two, hs i hi]
  have cs := sum_mul_sq_le_sq_mul_sq S b (fun i => b i * a i)
  rw [sum_congr rfl prod, sum_congr rfl hs] at cs
  refine (pow_le_pow_left₀ nonneg signal 2).trans (cs.trans ?_)
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg weights)
  apply sum_le_sum
  intro i hi
  rw [mul_pow, hs i hi, eq i hi]
  exact mul_le_mul_of_nonneg_left (one (A i) (p i) (f i) (size i hi)) (weights i hi)

end
end OneReturnAtTheOriginalForcedSeed
#print axioms OneReturnAtTheOriginalForcedSeed.flex
#print axioms OneReturnAtTheOriginalForcedSeed.identity
#print axioms OneReturnAtTheOriginalForcedSeed.one
#print axioms OneReturnAtTheOriginalForcedSeed.original
