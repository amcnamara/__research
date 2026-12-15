import Mathlib.Tactic.Abel
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace RecurrentCornerAndSpectatorWeights
open Finset

/-- Repeating the smaller Kraus operators avoids a scalar square root.
Only the right inverse identity is needed for the column computation. -/
theorem cayley {R : Type*} [Ring R] [StarRing R] {ι : Type*}
    (s : Finset ι) (X : ι → R) (Y V : R)
    (sq : ∑ i ∈ s, star (X i) * X i = Y + star Y)
    (iv : (1+Y)*V = 1) :
    star ((1-Y)*V) * ((1-Y)*V) +
    ((∑ i ∈ s, star (X i*V) * (X i*V)) +
     (∑ i ∈ s, star (X i*V) * (X i*V))) = 1 := by
  have h : ∑ i ∈ s, star (X i*V) * (X i*V) = star V * (Y+star Y) * V := by
    rw [← sq,mul_sum,sum_mul]
    refine sum_congr rfl ?_
    intro i _
    simp only [star_mul,mul_assoc]
  have c : star (1-Y) * (1-Y) + ((Y+star Y)+(Y+star Y)) =
      star (1+Y) * (1+Y) := by
    simp only [star_sub,star_add,star_one,sub_mul,mul_sub,one_mul,mul_one,
      add_mul,mul_add]
    abel
  rw [h, star_mul]
  calc
    _ = star V * (star (1-Y) * (1-Y) + ((Y+star Y)+(Y+star Y))) * V := by
          simp only [mul_add,add_mul,mul_assoc]
    _ = star ((1+Y)*V) * ((1+Y)*V) := by rw [c,star_mul]; simp only [mul_assoc]
    _ = 1 := by simp [iv]

/-- A Kraus column landing in one recurrent corner, with lifted adjoints
on that corner, writes its range projection as an algebra element. -/
theorem corner {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R]
    {ι : Type*} (s : Finset ι) (M : Subalgebra ℝ R) (P : R)
    (A C : ι → R) (inside : ∀ i ∈ s, A i ∈ M ∧ C i ∈ M)
    (tp : ∑ i ∈ s, star (A i) * A i = 1)
    (rangeP : ∀ i ∈ s, P * A i = A i)
    (lift : ∀ i ∈ s, C i * P = P * star (A i) * P) : P ∈ M := by
  have same : P = ∑ i ∈ s, C i * A i := by
    calc
      P = P * (∑ i ∈ s, star (A i) * A i) := by rw [tp,mul_one]
      _ = ∑ i ∈ s, C i * A i := by
        rw [mul_sum]
        refine sum_congr rfl ?_
        intro i hi
        calc
          _ = P * star (A i) * (P * A i) := by rw [rangeP i hi, mul_assoc]
          _ = C i * A i := by
            rw [← mul_assoc, ← lift i hi, mul_assoc, rangeP i hi]
  rw [same]
  exact M.sum_mem (fun i hi => M.mul_mem (inside i hi).2 (inside i hi).1)

/-- Only one specified marked position needs to be live.
The factor ν on each spectator is precisely the probability to leave it out. -/
theorem designated {ι : Type*} [DecidableEq ι] (S : Finset ι) (j : ι) (hj : j ∈ S)
    {ν : ℝ} :
    (1-ν)*ν^(S.card-1) =
      ∑ J ∈ S.powerset, if J = {j} then (1-ν)^J.card * ν^(S.card-J.card)
                         else 0 := by
  classical
  rw [sum_ite_eq' S.powerset, if_pos (mem_powerset.mpr (singleton_subset_iff.mpr hj))]
  rw [card_singleton,pow_one]

/-- r is the eighth root of the dimension, w the fourth root of the vector error.
The right side uses only its row and column budgets. -/
theorem oneSide {ι : Type*} (S : Finset ι) (X Y : ι → ℝ) {r w D : ℝ}
    (hr : 0 ≤ r) (hw : 0 ≤ w) (hd : 0 ≤ D)
    (left : ∑ i ∈ S, (X i)^2 ≤ D*r^6*w^2)
    (right : ∑ i ∈ S, (Y i)^2 ≤ D*r^4) :
    ∑ i ∈ S, X i*Y i ≤ D*r^5*w := by
  have a := sum_mul_sq_le_sq_mul_sq S X Y
  have b : (∑ i ∈ S, X i*Y i)^2 ≤ (D*r^5*w)^2 := calc
    _ ≤ _ := a
    _ ≤ D*r^6*w^2 * (D*r^4) := by
      exact mul_le_mul left right (by positivity) (by positivity)
    _ = _ := by ring
  nlinarith only [b, show 0 ≤ D*r^5*w by positivity]

#print axioms cayley
#print axioms corner
#print axioms designated
#print axioms oneSide
end RecurrentCornerAndSpectatorWeights
