import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The real part of the two-run overlap, followed by measuring both labels.
    Use the real inner product on a complex space. The phase response and
    the survival tests supply the input vectors and scalar weights. -/
namespace TwoMaskReadouts
open Finset
open scoped RealInnerProductSpace

variable {G I A : Type*} [Fintype G] [AddCommGroup G] [Fintype I]
  [NormedAddCommGroup A] [InnerProductSpace ℝ A]

/-- The two offsets share one center but otherwise are independent. -/
theorem shift (v : G → A) (ψ : A) (unit : ‖ψ‖ = 1) (s : I → G) :
    ((Fintype.card I : ℝ) * ∑ b, ⟪v b, ψ⟫)^2 ≤
      (Fintype.card G : ℝ) * ∑ b, ∑ i, ∑ j, ⟪v (b + s i), v (b + s j)⟫ := by
  let t (b : G) := ∑ i, v (b + s i)
  have total : (∑ b, ⟪t b, ψ⟫) = (Fintype.card I : ℝ) * ∑ b, ⟪v b, ψ⟫ := by
    simp only [t, sum_inner]
    rw [sum_comm]
    have perm (i : I) : (∑ b, ⟪v (b + s i), ψ⟫) = ∑ b, ⟪v b, ψ⟫ :=
      Equiv.sum_comp (Equiv.addRight (s i)) (fun b => ⟪v b, ψ⟫)
    simp only [perm, sum_const, card_univ, nsmul_eq_mul]
  rw [← total]
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : G => (1:ℝ)) (fun b => ⟪t b, ψ⟫)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
  refine cs.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (by positivity))
  have c := abs_real_inner_le_norm (t b) ψ
  rw [unit, mul_one] at c
  have cc := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs, ← real_inner_self_eq_norm_sq] at cc
  rw [sum_comm]
  simpa only [t, sum_inner, inner_sum] using cc

variable {J : Type*} [Fintype J]

/-- A fixed edge. x and y are clean amplitudes in absolute value.
    m vanishes on discarded pairs. The first force weight
    times the number of allowed first labels is at most one. -/
theorem measure (w r : ℝ) (hw : 0 ≤ w) (hr : 0 ≤ r)
    (h : w * Fintype.card I ≤ 1)
    (x : I → ℝ) (y : J → ℝ) (m : I → J → ℝ) :
    (w*r * ∑ i, ∑ j, x i * m i j * y j)^2 ≤
      (w*r * ∑ i, ∑ j, (x i)^2 * (m i j)^2) * (r * ∑ j, (y j)^2) := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun z : I × J => x z.1 * m z.1 z.2)
    (fun z => y z.2)
  simp only [Fintype.sum_prod_type, mul_pow, sum_const, card_univ, nsmul_eq_mul] at cs
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left cs (sq_nonneg _)).trans ?_
  have aux : 0 ≤ w*r*(∑ i, ∑ j, (x i)^2 * (m i j)^2) * (r * ∑ j, (y j)^2) := by
    positivity
  have endb := mul_le_mul_of_nonneg_right h aux
  rw [one_mul] at endb
  exact (le_of_eq (by ring)).trans endb

/-- Sum over all retained edges, allowing a separate overlap charge for
    repeated offsets and any small list. -/
theorem joint (x j p : I → ℝ) (hj : ∀ i, 0 ≤ j i) (hp : ∀ i, 0 ≤ p i)
    (cs : ∀ i, (x i)^2 ≤ j i*p i) (z : ℝ) (hz : z ≤ ∑ i, x i) :
    (max z 0)^2 ≤ (∑ i, j i) * (∑ i, p i) := by
  have step (i : I) : x i ≤ √(j i) * √(p i) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (hj i), Real.sq_sqrt (hp i)]
    exact cs i
  have top : max z 0 ≤ ∑ i, √(j i) * √(p i) :=
    max_le (hz.trans (sum_le_sum fun i _ => step i)) (by positivity)
  have sum := sum_mul_sq_le_sq_mul_sq univ (fun i => √(j i)) (fun i => √(p i))
  simp only [Real.sq_sqrt (hj _), Real.sq_sqrt (hp _)] at sum
  exact (pow_le_pow_left₀ (le_max_right _ _) top 2).trans sum

/-- Binary coefficient argument in the collision bound. A column
    distinguishing the two right sides has odd overlap with the first
    pair indicator. Thus the Gram matrix cannot vanish. -/
theorem gram {R : Type*} [CommRing R] (a : I → J → R) (u v : J → R)
    (h : (∑ i, (∑ j, a i j * u j) * (∑ k, a i k * v k)) ≠ 0) :
    ∃ j k, (∑ i, a i j * a i k) ≠ 0 := by
  by_contra! no
  apply h
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro j _
  rw [sum_comm]
  apply sum_eq_zero
  intro k _
  have z : (∑ i, (a i j * a i k) * (u k * v j)) = 0 := by
    rw [← sum_mul, no, zero_mul]
  rw [← z]
  apply sum_congr rfl
  intro i _
  ring

#print axioms gram
#print axioms shift
#print axioms measure
#print axioms joint
end TwoMaskReadouts
