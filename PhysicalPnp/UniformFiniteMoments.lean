import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

/-! Exact moments and a finite-sample tail bound for independently repeated
uniform finite measurements. All averages and output probabilities are rational. -/
namespace PhysicalPnp.UniformFiniteMoments

open scoped BigOperators
variable {X : Type*} [Fintype X] [Nonempty X]

def total (f : X → ℚ) (n : ℕ) (samples : Fin n → X) : ℚ := ∑ i, f (samples i)

def moment {Y : Type*} [Fintype Y] (f : Y → ℚ) (k : ℕ) : ℚ := 𝔼 x, (f x)^k

@[simp] theorem moment_zero {Y : Type*} [Fintype Y] [Nonempty Y] (f : Y → ℚ) : moment f 0 = 1 := by
  simp [moment, Fintype.expect_one]

omit [Nonempty X] in
private theorem accumulate (f : X → ℚ) (n k : ℕ) :
    moment (total f (n+1)) k =
      ∑ j ∈ Finset.range (k+1), moment f j * moment (total f n) (k-j) * k.choose j := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => X)
  have reduce (v : X × (Fin n → X)) : total f (n+1) (e v) = f v.1 + total f n v.2 := by
    rcases v with ⟨a, xs⟩
    simp [total, e, Fin.sum_univ_succ, Fin.consEquiv_apply]
  unfold moment
  rw [← Fintype.expect_equiv e _ (fun x => total f (n+1) x ^ k) (fun _ => rfl)]
  simp only [reduce, add_pow, Finset.expect_sum_comm, ← Finset.expect_mul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  rw [← Finset.univ_product_univ, Finset.expect_product]
  exact (Fintype.expect_mul_expect (fun a => f a ^ j) (fun xs => total f n xs ^ (k-j))).symm

/-- For zero-mean samples the variance of the sum is additive, and its
fourth moment contains one single-coordinate and three paired terms. -/
theorem centered (f : X → ℚ) (center : moment f 1 = 0) (n : ℕ) :
    moment (total f n) 1 = 0 ∧
    moment (total f n) 2 = n * moment f 2 ∧
    moment (total f n) 4 = n * moment f 4 + 3*n*((n:ℚ)-1)*(moment f 2)^2 := by
  induction n with
  | zero => simp [moment, total]
  | succ n ih =>
    obtain ⟨a,b,c⟩ := ih
    constructor
    · rw [accumulate]
      norm_num [Finset.sum_range_succ, a, center]
    constructor
    · rw [accumulate]
      norm_num [Finset.sum_range_succ, a, b, center, Nat.choose]
      ring
    · rw [accumulate]
      norm_num [Finset.sum_range_succ, a, b, c, center, Nat.choose]
      ring

def errorMass (f : X → ℚ) (n : ℕ) (threshold : ℚ) : ℚ :=
  𝔼 x, if threshold ≤ |total f n x| then 1 else 0

theorem chebyshev (f : X → ℚ) (center : moment f 1 = 0) (n : ℕ) (r : ℚ) (pos : 0 < r) :
    r^2 * errorMass f n r ≤ n * moment f 2 := by
  rw [← (centered f center n).2.1, moment, errorMass, Finset.mul_expect]
  apply Finset.expect_le_expect
  intro x _
  split_ifs with large
  · simpa [sq_abs] using pow_le_pow_left₀ pos.le large 2
  · simp [sq_nonneg]

theorem translate (f : X → ℚ) (c : ℚ) :
    moment (fun x => f x - c) 1 = moment f 1 - c ∧
    moment (fun x => f x - c) 2 = moment f 2 - 2*c*moment f 1 + c^2 := by
  have expand (x : X) : (f x - c)^2 = (f x)^2 - (2*c)*f x + c^2 := by ring
  simp only [moment, pow_one, expand, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    ← Finset.mul_expect, Fintype.expect_const, and_self]

end PhysicalPnp.UniformFiniteMoments
