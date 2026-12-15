import Mathlib.Tactic

/- Exact pieces of the finite and limiting tests for a pair with a fixed referee. -/
namespace PerfectTraceTests

theorem bothDirections (a b a' b' r : ℝ) (pureIn : a + b = 2*r)
    (pureOut : a' + b' = 2*r) (alice : a' ≤ a) (bob : b' ≤ b) :
    a - a' = 0 ∧ b - b' = 0 := by
  constructor <;> linarith

/-- The auxiliary state can change. The same two powers occur on summing
the diagonal words, so one common nonzero factor can be removed. -/
theorem cancellation {K : Type*} [Field K] {u v x y p q : K} (hp : p ≠ 0)
    (word : u*p = v*q) (powers : x*p = y*q) : u*y = v*x := by
  apply mul_right_cancel₀ hp
  linear_combination y * word - v * powers

/-- A normalized extra local density has no effect on the weighted tests. -/
theorem extraFactor {I J K : Type*} [Fintype I] [Fintype J] [CommSemiring K]
    (a : I → K) (b : J → K) (one : ∑ j, b j = 1) :
    ∑ i, ∑ j, a i * b j = ∑ i, a i := by
  simp_rw [← Finset.mul_sum, one, mul_one]

/-- It suffices to test an invariant linear space containing the empty word. -/
theorem allWords {K A J : Type*} [Field K] [Ring A] [Algebra K A]
    (S : Submodule K A) (e : (1 : A) ∈ S) (x : J → A)
    (step : ∀ i, ∀ u ∈ S, x i * u ∈ S)
    (f : A →ₗ[K] K) (kills : ∀ u ∈ S, f u = 0) (w : List J) :
    f (w.map x).prod = 0 := by
  apply kills
  induction w with
  | nil => exact e
  | cons i _ ih =>
    rw [List.map_cons, List.prod_cons]
    exact step i _ ih

/-- Every maximizing assignment of signs agrees term by term, as used
when an automorphism fixes the rational trace norm. -/
theorem extremal {I : Type*} [Fintype I] (a b : I → ℝ)
    (upper : ∀ i, b i ≤ |a i|) (full : ∑ i, b i = ∑ i, |a i|) :
    ∀ i, b i = |a i| := by
  intro i
  by_contra h
  have lt : ∑ j, b j < ∑ j, |a j| :=
    Finset.sum_lt_sum (fun j _ => upper j)
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (upper i) h⟩
  exact lt.ne full

end PerfectTraceTests
