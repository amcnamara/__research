import Mathlib

/-! Signed loss on one clause, with public activation before averaging.
`projection` takes orthogonality of the row characters as a hypothesis. -/
namespace SixSignsOnTheGenuineClause

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem six (a b c : Bool) (ok : (a || b || c) = true) :
    sign a + sign b + sign c + sign a * sign b + sign a * sign c + sign b * sign c
      = if (xor (xor a b) c) then 0 else -2 := by
  cases a <;> cases b <;> cases c <;> first | contradiction | decide

theorem tied (a c : Bool) (ok : (a || c) = true) :
    sign a + sign c + sign a * sign c = -1 := by
  cases a <;> cases c <;> first | contradiction | decide

open Finset
variable {Y Q : Type} [Fintype Y] [Fintype Q]

theorem projection [DecidableEq Q] (W : Q → Y → ℝ) (b : Q → ℝ)
    (orth : ∀ i j, ∑ y, W i y * W j y = if i = j then (Fintype.card Q : ℝ) else 0) :
    ∑ y, (∑ i, b i * W i y)^2 =
        (Fintype.card Q : ℝ) * ∑ i, b i ^ 2 := by
  have cross (i j : Q) : (∑ y, b i * W i y * (b j * W j y)) =
      b i * b j * (if i = j then (Fintype.card Q : ℝ) else 0) := by
    rw [← orth i j, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [sq, sum_mul, mul_sum]
  rw [sum_comm]
  conv_lhs =>
    enter [2, i]
    rw [sum_comm]
  simp_rw [cross]
  exact sum_congr rfl fun i _ => by simp [mul_ite, mul_comm]

omit [Fintype Y] in
/-- B may be a lower bound on mass times the minimum support of a nonzero
owner-local demand. Each of six characters has squared energy at most rho. -/
theorem localLimit (V : Finset Y) (u : Fin 6 → Y → ℝ) (p : Y → ℝ) (ρ B : ℝ)
    (identity : ∀ y ∈ V, ∑ i, u i y = -2 * p y)
    (energy : ∀ i, ∑ y ∈ V, u i y ^ 2 ≤ ρ)
    (h₀ : 0 ≤ B) (lower : B ≤ ∑ y ∈ V, p y) :
    B^2 ≤ 9 * (V.card : ℝ) * ρ := by
  have sqB : B^2 ≤ (∑ y ∈ V, p y)^2 := by gcongr
  have bound : ∑ y ∈ V, 4 * p y ^ 2 ≤
      ∑ y ∈ V, 6 * ∑ i, u i y ^ 2 := by
    refine sum_le_sum fun y hy => ?_
    have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 6 => (1:ℝ)) (fun i => u i y)
    simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, identity y hy] at h
    nlinarith
  rw [← mul_sum, ← mul_sum, sum_comm (s := V) (t := univ)] at bound
  have cap : (∑ i, ∑ y ∈ V, u i y ^ 2) ≤ 6 * ρ := by
    calc
      _ ≤ ∑ _ : Fin 6, ρ := sum_le_sum fun i _ => energy i
      _ = _ := by simp
  have total : ∑ y ∈ V, p y ^ 2 ≤ 9 * ρ := by linarith
  have h := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℝ)) p
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  calc
    _ ≤ _ := sqB.trans h
    _ ≤ (V.card : ℝ) * (9 * ρ) := by gcongr
    _ = _ := by ring

#print axioms six
#print axioms tied
#print axioms projection
#print axioms localLimit

end SixSignsOnTheGenuineClause
