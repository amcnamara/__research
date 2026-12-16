import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite fourth moment transfer, with a separate coefficient bound for
each unmeasured work label. Magnitudes of Fourier coefficients are real.
No bound on the number of work states appears in the conclusion. -/
namespace VerifiedFourierMass
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

theorem pairing (a b : I → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i, a i * b i)^4 ≤
      (∑ i, a i)^2 * ((∑ i, (a i)^2) * ∑ i, (b i)^4) := by
  have aux := sum_mul_sq_le_sq_mul_sq univ (fun i => √(a i))
    (fun i => √(a i) * b i)
  simp only [← mul_assoc, ← sq, mul_pow, Real.sq_sqrt (ha _)] at aux
  have aux' := sum_mul_sq_le_sq_mul_sq univ a (fun i => (b i)^2)
  simp only [← pow_mul] at aux'
  rw [show 4 = 2 * 2 by decide, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) aux 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left aux' (sq_nonneg _)

/-- The overlap is the successful mass p. The fourth moment hypothesis
is for the Fourier transform of only the verified part. K = Λ / Q. -/
theorem record (a b : I → ℝ) (D K p L : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hK : 0 ≤ K) (hp : 0 ≤ p)
    (overlap : p ≤ ∑ i, a i * b i)
    (budget : (∑ i, a i)^2 ≤ D * L^2)
    (fourth : D * ∑ i, (b i)^4 ≤ K * p^2) :
    p^2 ≤ L^2 * ((∑ i, (a i)^2) * K) := by
  by_cases h : p = 0
  · rw [h,zero_pow (by decide : 2 ≠ 0)]
    positivity
  apply le_of_mul_le_mul_right _ (pow_pos (lt_of_le_of_ne hp (Ne.symm h)) 2)
  calc
    _ = p^4 := by ring
    _ ≤ _ := (pow_le_pow_left₀ hp overlap 4).trans (pairing a b ha)
    _ ≤ D*L^2 * ((∑ i, (a i)^2) * ∑ i, (b i)^4) :=
      mul_le_mul_of_nonneg_right budget (by positivity)
    _ = L^2 * (∑ i, (a i)^2) * (D * ∑ i, (b i)^4) := by ring
    _ ≤ L^2 * (∑ i, (a i)^2) * (K * p^2) :=
      mul_le_mul_of_nonneg_left fourth (by positivity)
    _ = _ := by ring

theorem combine (p L r : J → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (hp : ∀ j, 0 ≤ p j) (hr : ∀ j, 0 ≤ r j)
    (h : ∀ j, (p j)^2 ≤ (L j)^2 * (r j * K))
    (mass : (∑ j, r j) ≤ 1) :
    (∑ j, p j)^2 ≤ (∑ j, (L j)^2) * K := by
  have bound : ∀ j, p j ≤ |L j| * √(r j * K) := by
    intro j
    have sq := h j
    rw [← sq_abs (L j), ← Real.sq_sqrt (mul_nonneg (hr j) hk), ← mul_pow] at sq
    exact le_of_sq_le_sq sq (by positivity)
  refine (pow_le_pow_left₀ (sum_nonneg fun j _ => hp j)
    (sum_le_sum fun j _ => bound j) 2).trans ?_
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun j => |L j|) (fun j => √(r j*K))
  simp only [sq_abs, Real.sq_sqrt (mul_nonneg (hr _) hk), ← sum_mul] at cs
  have last := mul_le_mul_of_nonneg_right mass hk
  rw [one_mul] at last
  exact cs.trans (mul_le_mul_of_nonneg_left last (by positivity))

#print axioms pairing
#print axioms record
#print axioms combine
end VerifiedFourierMass
