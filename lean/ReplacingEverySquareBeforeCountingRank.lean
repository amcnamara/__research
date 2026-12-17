import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/- The basis indices are Fourier characters on edge blocks. Labels group
   them by small vertex cuts. There is no bound on the coefficients or
   on the number of squares. -/
namespace BeforeCountingRank
open Finset

variable {I C A : Type*} [Fintype I] [Fintype C] [Fintype A] [DecidableEq C]

def group (key : I → C) (sign coef : I → ℝ) (c : C) :=
  ∑ i, if key i = c then sign i * coef i else 0

theorem linear (key : I → C) (sign coef : I → ℝ) (w : C → ℝ) :
    ∑ c, group key sign coef c * w c =
    ∑ i, sign i * coef i * w (key i) := by
  unfold group
  simp_rw [sum_mul]
  rw [sum_comm]
  simp

/-- A scalar entry of the replacement, valid also after applying any
    linear functional that vanishes on all the charged differences. -/
theorem replaceBoth (key : I → C) (sign coef : I → ℝ) (w : C → C → ℝ) :
    (∑ c, ∑ d, group key sign coef c * group key sign coef d * w c d) =
    ∑ i, ∑ j, coef i * coef j * (sign i * sign j * w (key i) (key j)) := by
  let q := group key sign coef
  calc
    _ = ∑ c, q c * ∑ d, q d * w c d := by simp [q, mul_sum, mul_assoc]
    _ = ∑ i, sign i * coef i * ∑ d, q d * w (key i) d :=
      linear key sign coef (fun c => ∑ d, q d * w c d)
    _ = _ := by
      refine sum_congr rfl fun i _ => ?_
      rw [show ∑ d, q d * w (key i) d =
        ∑ j, sign j * coef j * w (key i) (key j) from
          linear key sign coef (w (key i)), mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring

def moment (key : I → C) (sign coef : I → ℝ) : ℝ :=
  ∑ i, ∑ j, coef i * coef j *
     (sign i * sign j * if key i = key j then (1 : ℝ) else 0)

theorem folded (key : I → C) (sign coef : I → ℝ) :
    moment key sign coef = ∑ c, (group key sign coef c)^2 := by
  have h := replaceBoth key sign coef (fun c d => if c = d then 1 else 0)
  simpa [moment, pow_two] using h.symm

theorem price (key : I → C) (sign : I → ℝ) (coef : A → I → ℝ) :
    (∑ a, ∑ c, ∑ d, |group key sign (coef a) c * group key sign (coef a) d|) ≤
      (Fintype.card C : ℝ) * ∑ a, moment key sign (coef a) := by
  rw [mul_sum]
  apply sum_le_sum
  intro a _
  rw [folded]
  let q := group key sign (coef a)
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : C => (1 : ℝ)) (fun i => |q i|)
  have uu : (∑ i, |q i|)^2 ≤ (Fintype.card C : ℝ) * ∑ i, (q i)^2 := by
    simpa [sq_abs] using h
  simp_rw [abs_mul, ← mul_sum, ← sum_mul]
  simpa only [q, pow_two] using uu

/-- The two summands agree after changing signs when the vertex check
    fails. Only unmatched subsets at the truncation can contribute. -/
theorem boundary {J : Type*} (bulk : Finset J) (flip : J → J)
    (maps : ∀ j ∈ bulk, flip j ∈ bulk)
    (inv : ∀ j ∈ bulk, flip (flip j) = j)
    (w : J → ℝ) (bad : ∀ j ∈ bulk, w (flip j) = - w j) :
    ∑ j ∈ bulk, w j = 0 := by
  have h : ∑ j ∈ bulk, w (flip j) = ∑ j ∈ bulk, w j := by
    refine sum_bij (fun j _ => flip j) maps ?_ ?_ (fun _ _ => rfl)
    · intro i hi j hj he
      exact (inv i hi).symm.trans ((congrArg flip he).trans (inv j hj))
    · intro j hj
      exact ⟨_, maps j hj, inv j hj⟩
  rw [sum_congr rfl bad, sum_neg_distrib] at h
  exact eq_zero_of_neg_eq h

#print axioms replaceBoth
#print axioms folded
#print axioms price
#print axioms boundary
end BeforeCountingRank
