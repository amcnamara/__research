import Mathlib.Tactic

/- The finite estimates in the log-moment comparison. -/
namespace ReturningSchmidtMoments
open Finset

variable {ι : Type*}

theorem fidelity [Fintype ι] (a b : ι → ℝ) (ha : ∑ i, (a i)^2 = 1) (hb : ∑ i, (b i)^2 = 1) :
    ∑ i, (a i - b i)^2 = 2 * (1 - ∑ i, a i * b i) := by
  calc
    _ = ∑ i, (a i)^2 + ∑ i, (b i)^2 - 2 * ∑ i, a i * b i := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [ha, hb]; ring

/-- Paired amplitudes after the optimal matching. Each scalar Taylor test
has a linear part and a uniformly quadratic remainder, including at zero. -/
theorem linearize [Fintype ι] (a b d z : ι → ℝ) (M : ℝ)
    (ht : ∀ i, |z i - d i * (a i - b i)| ≤ M * (a i - b i)^2) :
    |∑ i, z i| ≤ Real.sqrt (∑ i, (d i)^2) * Real.sqrt (∑ i, (a i - b i)^2) +
      M * ∑ i, (a i - b i)^2 := by
  have h : |∑ i, d i * (a i - b i)| ≤
      Real.sqrt (∑ i, (d i)^2) * Real.sqrt (∑ i, (a i - b i)^2) := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ ∑ i, (d i)^2)]
    exact (Real.le_sqrt_of_sq_le (by
      rw [sq_abs]
      exact sum_mul_sq_le_sq_mul_sq univ d (fun i => a i - b i)))
  have g : |(∑ i, z i) - ∑ i, d i * (a i - b i)| ≤ M * ∑ i, (a i - b i)^2 := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ht i))
  have aux (x y : ℝ) : |x| ≤ |y| + |x-y| := by
    simpa using abs_add_le y (x-y)
  exact (aux _ _).trans (add_le_add h g)

/-- The identity is for the count measure, including its exponential density. -/
theorem speed (e h j u : ℝ) (he : 0 < e) (hh : 0 < h)
    (hvel : e^2 * h * u = e^2 * j) :
    (-u / (2 * e))^2 * (e^2*h) = j^2/(4*h) := by
  have hv : h*u = j := by apply mul_left_cancel₀ (sq_pos_of_pos he).ne'; rwa [← mul_assoc]
  rw [← hv]
  field_simp
  ring

/-- Cancellation of all low moments eliminates every corresponding Taylor term. -/
theorem matching [DecidableEq ι] (p q g : ι → ℝ) (r : Finset ι) (i : ι)
    (hi : i ∉ r) (eq : ∀ j ∈ r, p j = q j) :
    (∑ j ∈ insert i r, p j * g j) - (∑ j ∈ insert i r, q j * g j) =
    (p i - q i) * g i := by
  have h : (∑ j ∈ r, p j * g j) = ∑ j ∈ r, q j * g j :=
    sum_congr rfl (fun j hj => by rw [eq j hj])
  rw [sum_insert hi, sum_insert hi, h]
  ring

end ReturningSchmidtMoments
