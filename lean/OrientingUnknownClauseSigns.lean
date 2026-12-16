import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Round a list of fits from sparse coordinate labels. The assumed conditions
are on row weights, the space and two normal equations. No hypothesis on
particular label guesses getting the signs right is used. -/
namespace OrientingUnknownClauseSigns
open Finset

variable {I J : Type*} [Fintype I] [Fintype J]

def loss (s x : I → ℝ) : ℝ := ∑ i, (s i - x i)^2

noncomputable def miss (s x : I → ℝ) : ℝ :=
  ∑ i, if (x i < 0) = (s i < 0) then (0 : ℝ) else 1

theorem rounding (s x : I → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    miss s x ≤ loss s x := by
  apply sum_le_sum
  intro i _
  split_ifs with h
  · exact sq_nonneg _
  · rcases hs i with a|a <;> rw [a] at h ⊢ <;> norm_num at h <;>
      nlinarith [sq_nonneg (x i)]

/-- The average row weight controls the residual of at least one of the
    fits on the sparse supports. The true nearest vector is only a comparator. -/
theorem oneFit [Nonempty J] (s p : I → ℝ) (x w : J → I → ℝ)
    (nn : ∀ j i, 0 ≤ w j i)
    (hw : ∀ i, ∑ j, w j i ≤ 72 * Fintype.card J)
    (cover : ∀ j, loss p (x j) ≤ ∑ i, w j i * (p i - x j i)^2)
    (normal : ∀ j, ∑ i, (s i - p i) * (p i - x j i) = 0)
    (fit : ∀ j, ∑ i, w j i * ((s i - x j i) * (p i - x j i)) = 0) :
    ∃ j, loss s (x j) ≤ 73 * loss s p := by
  let r (j : J) := ∑ i, w j i * (s i - p i)^2
  have avg : (∑ j, r j) ≤ ∑ _ : J, 72 * loss s p := by
    dsimp [r, loss]
    rw [sum_comm, sum_const, nsmul_eq_mul, ← mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_mul, card_univ, mul_comm (Fintype.card J : ℝ)]
    exact mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)
  have ev : ∃ j, r j ≤ 72 * loss s p := by
    by_contra h
    have hh (i : J) : 72 * loss s p < r i := lt_of_not_ge fun hi => h ⟨i, hi⟩
    exact not_lt_of_ge avg (sum_lt_sum_of_nonempty univ_nonempty fun i _ => hh i)
  obtain ⟨j, hj⟩ := ev
  have P : loss s (x j) = loss s p + loss p (x j) + 2 *
      ∑ i, (s i - p i) * (p i - x j i) := by
    dsimp [loss]
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have Q : r j = (∑ i, w j i * (s i - x j i)^2) +
      (∑ i, w j i * (p i - x j i)^2) - 2 *
      ∑ i, w j i * ((s i - x j i) * (p i - x j i)) := by
    dsimp [r]
    rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hn := sum_nonneg (s := univ) fun i _ =>
    mul_nonneg (nn j i) (sq_nonneg (s i - x j i))
  exact ⟨j, by linarith [cover j, normal j, fit j]⟩

/-- Search the public tables for all assignments on the read coordinates.
    The public fits use only those coordinates. The comparator is arbitrary
    subject to the ordinary least squares normal equations. -/
theorem list [DecidableEq I] [Nonempty J] (V : Set (I → ℝ)) (S : J → Finset I)
    (read : (j : J) → (↥(S j) → Bool) → I → ℝ) (w : J → I → ℝ)
    (nn : ∀ j i, 0 ≤ w j i)
    (hw : ∀ i, ∑ j, w j i ≤ 72 * Fintype.card J)
    (sparse : ∀ j i, i ∉ S j → w j i = 0)
    (cover : ∀ j, ∀ a ∈ V, ∀ b ∈ V, loss a b ≤ ∑ i, w j i * (a i - b i)^2)
    (inside : ∀ j l, read j l ∈ V)
    (fit : ∀ j l, ∀ y ∈ V,
      ∑ i : I, w j i *
        (((if h : i ∈ S j then if l ⟨i,h⟩ then (-1 : ℝ) else 1 else 0) -
          read j l i) * (y i - read j l i)) = 0)
    (s p : I → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (hp : p ∈ V)
    (normal : ∀ y ∈ V, ∑ i, (s i - p i) * (p i - y i) = 0) :
    ∃ j l, miss s (read j l) ≤ 73 * loss s p := by
  classical
  let label : (j : J) → (↥(S j) → Bool) := fun _ i => decide (s i.val < 0)
  let x (j : J) := read j (label j)
  have h (j : J) : ∑ i, w j i * ((s i - x j i) * (p i - x j i)) = 0 := by
    refine Eq.trans ?_ (fit j (label j) p hp)
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S j
    · rcases hs i with a|a <;> norm_num [hi, x, label, a]
    · simp [sparse j i hi]
  obtain ⟨j,hj⟩ := oneFit s p x w nn hw
    (fun j => cover j p hp _ (inside j _)) (fun j => normal _ (inside j _)) h
  exact ⟨j, label j, (rounding s (x j) hs).trans hj⟩

/-- Control a coordinate using the unnormalized cumulative weight u.
The terminal comparison follows from the total price growth per round. -/
theorem price (T : ℕ) (h : ℝ) (a : 0 < h) (ht : h^2 ≤ T)
    (w u : ℕ → ℝ) (nn : ∀ i, 0 ≤ w i) (cap : ∀ i, w i ≤ 12*h)
    (pos : ∀ i, 0 < u i) (start : u 0 = 1)
    (step : ∀ i, i < T → u (i+1) = u i * (1 + w i / (12*h)))
    (grow : u T ≤ h * (1+2/h)^T) :
    ∑ i ∈ range T, w i ≤ 72 * T := by
  have hlog (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
      x ≤ 2 * Real.log (1+x) := by
    have p : 0 < 1+x := by linarith
    have l := Real.log_le_sub_one_of_pos (inv_pos.mpr p)
    rw [Real.log_inv] at l
    have f : x/2 ≤ 1 - (1+x)⁻¹ := by
      rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ p]
      nlinarith
    linarith
  have potential (i : ℕ) (hi : i < T) :
      w i ≤ 24*h * (Real.log (u (i+1)) - Real.log (u i)) := by
    have b : 0 < 12*h := by positivity
    have d := div_nonneg (nn i) b.le
    have l := hlog _ d ((div_le_one b).mpr (cap i))
    rw [step i hi, Real.log_mul (pos i).ne' (by linarith), add_sub_cancel_left]
    have k := (div_le_iff₀ b).mp l
    linarith
  have l := sum_le_sum (s := range T) fun i hi => potential i (mem_range.mp hi)
  rw [← mul_sum, sum_range_sub (fun i => Real.log (u i)), start, Real.log_one, sub_zero] at l
  have f := Real.log_le_log (pos T) grow
  rw [Real.log_mul a.ne' (by positivity), Real.log_pow] at f
  have b : Real.log (u T) ≤ h + T * (2/h) := by
    have z := Real.log_le_sub_one_of_pos (show 0 < 1 + 2/h by positivity)
    have k := mul_le_mul_of_nonneg_left z (show 0 ≤ (T:ℝ) by positivity)
    linarith [Real.log_le_sub_one_of_pos a]
  refine l.trans ((mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 24*h)).trans ?_)
  have c : 24*h * (h + T * (2/h)) = 24*h^2 + 48*T := by
    field_simp
    ring
  linarith

#print axioms price
#print axioms oneFit
#print axioms list
end OrientingUnknownClauseSigns
