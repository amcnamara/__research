import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OneLiveCoordinateOnEntangledInputs

open Finset

/-- A restricted set of live positions on a fixed nonempty support S.
We round the geometric reward √3 down to 3/2 per untouched mark. -/
noncomputable def reward {ι : Type} (S J : Finset ι) : ℝ :=
  if J.card = 1 then ((1:ℝ)/3)^J.card * (2/3)^(S.card - J.card) *
    (3/2)^(S.card - 1) else 0

theorem singleton {ι : Type} (S : Finset ι) (h : S.Nonempty) :
    (1:ℝ)/3 ≤ ∑ J ∈ S.powerset, reward S J := by
  obtain ⟨j,hj⟩ := h
  have hmem : ({j} : Finset ι) ∈ S.powerset :=
    mem_powerset.mpr (singleton_subset_iff.mpr hj)
  have nonneg (i : Finset ι) (_ : i ∈ S.powerset) : 0 ≤ reward S i := by
    unfold reward
    split <;> positivity
  refine le_trans ?_ (single_le_sum nonneg hmem)
  unfold reward
  rw [card_singleton, if_pos rfl, pow_one, mul_assoc, ← mul_pow]
  norm_num

/-- r is the fourth root of the wire dimension, w the square root
of the vector error. price is one Gram response after summing the wire. -/
theorem projected {r w price δ m : ℝ} (hr : 1 ≤ r)
    (hw : 0 ≤ w) (hu : w ≤ 1)
    (hd : δ ≤ 3*r*w^2)
    (hm : m ≤ 2*(90*r)*δ + (w^4 + 2*δ)/3)
    (hp : price^2 ≤ r^4*m) :
    price ≤ 24 * r^3*w := by
  have h0 : 0 ≤ r := by linarith
  have h1 : w^2 ≤ 1 := by nlinarith
  have h2 : w^4 ≤ r^2*w^2 := by
    rw [show w^4 = w^2*w^2 from by ring]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg w)
  have h3 : r*w^2 ≤ r^2*w^2 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg w)
  have h4 : m ≤ 543*r^2*w^2 := by
    linarith only [hm, hd, h2, h3, mul_le_mul_of_nonneg_left hd h0,
                   mul_nonneg (sq_nonneg r) (sq_nonneg w)]
  have h5 : price^2 ≤ (24*r^3*w)^2 := by
    linarith only [hp, mul_le_mul_of_nonneg_left h4 (show 0 ≤ r^4 by positivity),
                   sq_nonneg (r^3*w)]
  nlinarith only [h5, show 0 ≤ 24*r^3*w by positivity]

theorem combined {r w x y d : ℝ} (hr : 1 ≤ r)
    (hw : 0 ≤ w) (hu : w ≤ 1)
    (left : x ≤ 24*r^3*w) (right : y ≤ 24*r^3*w)
    (h : d ≤ 7*w^4/2 + 3*(x+y)) : d ≤ 150*r^3*w := by
  have a : w^2 ≤ 1 := by nlinarith
  have b : 1 ≤ r^2 := by nlinarith
  have c : w^3 ≤ r^3 := by nlinarith [mul_le_mul_of_nonneg_left a hw,
                                     mul_le_mul_of_nonneg_left b (show 0 ≤ r by linarith)]
  linarith [mul_le_mul_of_nonneg_right c hw, show 0 ≤ w^4 by positivity]

#print axioms singleton
#print axioms projected
#print axioms combined
end OneLiveCoordinateOnEntangledInputs
