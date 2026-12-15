import Mathlib.Tactic

namespace HiddenInputFibres
open Finset

/-- A pair estimate on a public list of maps can be summed on *any*
subset selected after the list was shown. The diagonal may cost one. -/
theorem pairs {ι α γ : Type} [DecidableEq α] (I : Finset ι) (T : Finset α)
    (X : Finset γ) (w : ι → ℝ) (a : ι → α → γ → ℝ)
    (b : ℝ) (price : ∀ t ∈ T, ∀ u ∈ T,
      ∑ i ∈ I, w i * ∑ x ∈ X, a i t x * a i u x ≤
        b + if t = u then 1 else 0) :
    ∑ i ∈ I, w i * ∑ x ∈ X, (∑ t ∈ T, a i t x)^2 ≤
      b * T.card^2 + T.card := by
  calc
    _ = ∑ t ∈ T, ∑ u ∈ T, ∑ i ∈ I, w i * ∑ x ∈ X, a i t x * a i u x := by
      simp_rw [sq, sum_mul_sum]
      conv_lhs =>
        arg 2; ext i; arg 2; rw [sum_comm]
        arg 2; ext t; rw [sum_comm]
      simp_rw [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ t ∈ T, ∑ u ∈ T, (b + if t = u then (1:ℝ) else 0) :=
      sum_le_sum fun t ht => sum_le_sum (price t ht)
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq, ite_mul, one_mul,
        zero_mul]
      rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun _ ht => if_pos ht)]
      simp only [sum_const, nsmul_eq_mul]
      ring

/-- Prefix mass has a different exceptional set: a pair with
the same second coordinate. Each address has at most X such partners. -/
theorem mass {ι α : Type} (I : Finset ι) (T : Finset α)
    (w : ι → ℝ) (a : ι → α → ℝ) (b X : ℝ)
    (row : ∀ t ∈ T, ∑ u ∈ T, ∑ i ∈ I, w i * (a i t * a i u) ≤
      b * T.card + X) :
    ∑ i ∈ I, w i * (∑ t ∈ T, a i t)^2 ≤
      b * T.card^2 + X * T.card := by
  calc
    _ = ∑ t ∈ T, ∑ u ∈ T, ∑ i ∈ I, w i * (a i t * a i u) := by
      simp_rw [sq, sum_mul_sum, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ ≤ ∑ _t ∈ T, (b * T.card + X) := sum_le_sum row
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- The low-order signed comparison needs a bound on the sum of
absolute values. Each incidence of an r-set pays at most twice per slot. -/
theorem truncate (K : ℕ) (e z : ℝ) (u v b : ℕ → ℝ)
    (hb : ∀ j < K, |b j| ≤ 2^j)
    (approx : ∀ j < K, |u j - v j| ≤ e * (z^j / j.factorial)) :
    |∑ j ∈ range K, b j * (u j - v j)| ≤
      e * ∑ j ∈ range K, (2*z)^j / j.factorial := by
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j hj
  rw [abs_mul]
  refine (mul_le_mul (hb j (mem_range.mp hj)) (approx j (mem_range.mp hj))
    (abs_nonneg _) (by positivity)).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

end HiddenInputFibres
