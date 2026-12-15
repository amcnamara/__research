import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Clock observations under the actual forced law. The Walsh characters can
be evaluated without knowing their orientation only in the analysis.
The algorithm calls the visible clock, not the hidden tests below.
-/
namespace SignedClockCharacters

variable {Ω J : Type*} [Fintype Ω]

def coef (w c : Ω → ℝ) := ∑ x, w x * c x

/-- +1 is a passing row. A third sign +1 means agreement of the two masks.
    Scale singleton and forced-double indicators by 2 and 8, respectively. -/
theorem density (a b c : ℝ) :
    2 * ((1 - a*b)/2) - 8 * ((1+a)*(1+b)*(1+c)/8) =
      -(a + b + 2*(a*b) + c + a*c + b*c + a*b*c) := by ring

/-- The clock response times the sampling weight is w. No sign or
    nonnegativity assumption on w is needed. -/
theorem seven (a b c w : Ω → ℝ) :
    coef w (fun i => 2*((1-a i*b i)/2) - 8*((1+a i)*(1+b i)*(1+c i)/8)) =
    -(coef w a + coef w b + 2 * coef w (fun i => a i * b i) + coef w c +
      coef w (fun i => a i * c i) + coef w (fun i => b i * c i) +
      coef w (fun i => a i * b i * c i)) := by
  simp only [coef, ← Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [density]
  ring

/-- A gap in a single time bin forces a large nonconstant coefficient. -/
theorem heavy (a b c w : Ω → ℝ) (d : ℝ)
    (h₁ : |coef w a| ≤ d) (h₂ : |coef w b| ≤ d) (h₃ : |coef w c| ≤ d)
    (h₄ : |coef w (fun i => a i * b i)| ≤ d)
    (h₅ : |coef w (fun i => a i * c i)| ≤ d)
    (h₆ : |coef w (fun i => b i * c i)| ≤ d)
    (h₇ : |coef w (fun i => a i * b i * c i)| ≤ d) :
    |coef w (fun i => 2*((1-a i*b i)/2) - 8*((1+a i)*(1+b i)*(1+c i)/8))| ≤
      8*d := by
  rw [seven]
  simp only [abs_le] at *
  constructor <;> linarith

/-- Multiplying a categorical clock by a fresh orthogonal sign test
    preserves the squared separation, averaged over the tests. -/
theorem signTest [Fintype J] [DecidableEq Ω] (a b : Ω → ℝ) (e : J → Ω → ℝ)
    (orth : ∀ i k, (∑ j, e j i * e j k) = if i = k then (Fintype.card J : ℝ) else 0) :
    (∑ j, (coef a (e j) - coef b (e j))^2) =
      (Fintype.card J : ℝ) * ∑ i, (a i - b i)^2 := by
  have one (j : J) :
      (coef a (e j) - coef b (e j))^2 =
        ∑ i, ∑ k, (a i - b i)*(a k - b k) * (e j i * e j k) := by
    simp only [coef, ← Finset.sum_sub_distrib, sq, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp_rw [one]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, orth]
  simp [mul_ite, Finset.sum_ite_eq, sq, mul_comm]

/-- Replace independent blocks in order. The matched-coordinate terms
    minus their independent copies telescope. -/
theorem replaceBlocks (p : ℕ → ℝ) (n : ℕ) (last : p n = 0) :
    (∑ i ∈ Finset.range n, (p i - p (i+1))) = p 0 := by
  have aux (k : ℕ) :
      (∑ i ∈ Finset.range k, (p i - p (i+1))) = p 0 - p k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      ring
  rw [aux, last, sub_zero]

/-- After fixing the other rows, w is the centered response divided
    by the number of possible row readings. A latent statistic of the
    projected row bits is a constant plus a short character expansion.
    These characters need only be known to the argument. -/
theorem oneRow (w g : Ω → ℝ) (I : Finset J) (c : J → ℝ)
    (e : J → Ω → ℝ) (a d : ℝ) (total : ∑ i, w i = 0)
    (expand : ∀ i, g i = a + ∑ j ∈ I, c j * e j i)
    (bound : ∀ j ∈ I, |c j| ≤ 1)
    (small : ∀ j ∈ I, |coef w (e j)| ≤ d) :
    |coef w g| ≤ I.card * d := by
  have ex : coef w g = ∑ j ∈ I, c j * coef w (e j) := by
    unfold coef
    simp_rw [expand, mul_add, Finset.mul_sum]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, total, zero_mul, zero_add,
      Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [ex]
  calc
    _ ≤ ∑ j ∈ I, |c j * coef w (e j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ I, d := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      have hu := mul_le_mul_of_nonneg_right (bound j hj) (abs_nonneg (coef w (e j)))
      rw [one_mul] at hu
      exact hu.trans (small j hj)
    _ = _ := by simp

end SignedClockCharacters

#print axioms SignedClockCharacters.density
#print axioms SignedClockCharacters.seven
#print axioms SignedClockCharacters.heavy
#print axioms SignedClockCharacters.signTest
#print axioms SignedClockCharacters.replaceBlocks

#print axioms SignedClockCharacters.oneRow
