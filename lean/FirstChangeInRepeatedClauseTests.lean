import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Error from a sweep of nearly simultaneous coordinate tests.
These are statements about real normed spaces, including realifications. -/
open Finset
namespace FirstChangeInRepeatedClauseTests
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Sweep

variable {ι : Type} [DecidableEq ι] (B : ι → E →ₗ[ℝ] E)
  (c : ℕ → ι) (z : ℕ → E) (s T : ℕ)

/- The ideal step with this label fixes the trajectory after its first visit. -/
omit [DecidableEq ι] in
theorem already (idem : ∀ i v, B i (B i v) = B i v)
    (comm : ∀ i j v, B i (B j v) = B j (B i v))
    (step : ∀ j ∈ Ico s T, z (j+1) = B (c j) (z j))
    (i : ℕ) (hi : i ∈ Ico s T) (j : ℕ) (hij : i+1 ≤ j) (hj : j ≤ T) :
    B (c i) (z j) = z j := by
  induction j, hij using Nat.le_induction with
  | base => rw [step i hi, idem]
  | succ j hij ih =>
    have sj : j ∈ Ico s T := mem_Ico.mpr
      ⟨le_trans (mem_Ico.mp hi).1 (le_trans (Nat.le_succ i) hij), hj⟩
    rw [step j sj, comm, ih (le_trans (Nat.le_succ j) hj)]

theorem path_length (hst : s ≤ T)
    (idem : ∀ i v, B i (B i v) = B i v)
    (comm : ∀ i j v, B i (B j v) = B j (B i v))
    (pyth : ∀ i v, ‖v - B i v‖^2 + ‖B i v‖^2 = ‖v‖^2)
    (step : ∀ j ∈ Ico s T, z (j+1) = B (c j) (z j)) :
    (∑ j ∈ Ico s T, ‖z j - z (j+1)‖) ≤
      Real.sqrt (↑((Ico s T).image c).card) * ‖z s‖ := by
  let d (j : ℕ) : ℝ := ‖z j - z (j+1)‖
  have total : ∑ j ∈ Ico s T, d j ^ 2 ≤ ‖z s‖ ^ 2 := by
    have eq : ∑ j ∈ Ico s T, d j ^ 2 = -‖z T‖ ^ 2 - (-‖z s‖ ^ 2) := by
      rw [← sum_Ico_sub (fun i => -‖z i‖^2) hst]
      refine sum_congr rfl ?_
      intro j h
      dsimp [d]
      rw [step j h]
      linarith only [pyth (c j) (z j)]
    rw [eq]
    linarith [sq_nonneg ‖z T‖]
  let U := (Ico s T).filter (fun j => d j ≠ 0)
  have before : ∀ i ∈ U, ∀ j ∈ U, c i = c j → i < j → False := by
    intro i hi j hj labels h
    obtain ⟨mj, nz⟩ := mem_filter.mp hj
    have e := already B c z s T idem comm step i (mem_filter.mp hi).1 j h
      (mem_Ico.mp mj).2.le
    exact nz (by simp [d, step j mj, ← labels, e])
  have count : U.card ≤ ((Ico s T).image c).card := by
    apply card_le_card_of_injOn c
    · exact fun _ h => mem_image_of_mem c (mem_filter.mp h).1
    intro i hi j hj eq
    exact le_antisymm (le_of_not_gt (before j hj i hi eq.symm))
      (le_of_not_gt (before i hi j hj eq))
  have ss : ∑ i ∈ U, d i ^ 2 ≤ ‖z s‖ ^ 2 :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => sq_nonneg (d i))).trans total
  have cs := sum_mul_sq_le_sq_mul_sq U (fun _ => (1:ℝ)) d
  simp only [one_pow, sum_const, nsmul_eq_mul, mul_one, one_mul] at cs
  have sc : (∑ i ∈ U, d i)^2 ≤ ↑((Ico s T).image c).card * ‖z s‖ ^ 2 :=
    cs.trans (mul_le_mul (Nat.cast_le.mpr count) ss
      (sum_nonneg (fun _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have eu : ∑ i ∈ U, d i = ∑ i ∈ Ico s T, d i := sum_filter_of_ne (fun _ _ h => h)
  have root := Real.le_sqrt_of_sq_le sc
  rwa [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _), eu] at root
end Sweep

section Series

variable (T : ℕ) (A B : ℕ → E →ₗ[ℝ] E) (U V : ℕ → ℕ → E →ₗ[ℝ] E)

def injection (s j : ℕ) (x : E) : E :=
  (A j - B j) (V s j x)

/-- Ideal prefix, one change, true suffix. -/
theorem first_change
    (baseU : ∀ i y, U i i y = y) (baseV : ∀ i y, V i i y = y)
    (left : ∀ i < T, ∀ y, U i T y = U (i+1) T (A i y))
    (right : ∀ s i, s ≤ i → i < T → ∀ y, V s (i+1) y = B i (V s i y))
    (s : ℕ) (hs : s ≤ T) (x : E) :
    U s T x - V s T x =
      ∑ j ∈ Ico s T, U (j+1) T (injection A B V s j x) := by
  have tel := sum_Ico_sub (fun j => -(U j T (V s j x))) hs
  simp only [baseU, baseV, sub_neg_eq_add, neg_add_eq_sub] at tel
  rw [← tel]
  refine sum_congr rfl ?_
  intro j h
  obtain ⟨sj,jt⟩ := mem_Ico.mp h
  rw [right s j sj jt, left j jt, injection, LinearMap.sub_apply, map_sub]

def shortSum (d : ℕ) (s : ℕ) (x : E) : E :=
  match d with
  | 0 => 0
  | k+1 => V s T x +
    ∑ j ∈ Ico s T, shortSum k (j+1) (injection A B V s j x)

/-- Retain orders strictly less than d. The error uses the cost of
a first perturbation on the ideal trajectory, with no count of rounds. -/
theorem truncation
    (baseU : ∀ i y, U i i y = y) (baseV : ∀ i y, V i i y = y)
    (left : ∀ i < T, ∀ y, U i T y = U (i+1) T (A i y))
    (right : ∀ s i, s ≤ i → i < T → ∀ y, V s (i+1) y = B i (V s i y))
    (C r : ℝ) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (suffix : ∀ s ≤ T, ∀ y, ‖U s T y‖ ≤ C * ‖y‖)
    (first : ∀ s ≤ T, ∀ y,
      ∑ j ∈ Ico s T, ‖injection A B V s j y‖ ≤ r * ‖y‖)
    (d : ℕ) (s : ℕ) (hs : s ≤ T) (x : E) :
    ‖U s T x - shortSum T A B V d s x‖ ≤ C * r^d * ‖x‖ := by
  induction d generalizing s x with
  | zero => simpa [shortSum] using suffix s hs x
  | succ d ih =>
    rw [shortSum, ← sub_sub, first_change T A B U V baseU baseV left right s hs x,
      ← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans (b := ∑ j ∈ Ico s T, C * r^d * ‖injection A B V s j x‖)
    · exact sum_le_sum (fun j hj => ih (j+1) (mem_Ico.mp hj).2 (injection A B V s j x))
    rw [← mul_sum, pow_succ, ← mul_assoc, mul_assoc (C * r^d)]
    exact mul_le_mul_of_nonneg_left (first s hs x) (mul_nonneg hC (pow_nonneg hr d))

end Series
end
end FirstChangeInRepeatedClauseTests

#print axioms FirstChangeInRepeatedClauseTests.path_length
#print axioms FirstChangeInRepeatedClauseTests.first_change
#print axioms FirstChangeInRepeatedClauseTests.truncation
