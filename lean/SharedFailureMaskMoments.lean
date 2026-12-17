import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/- Count two independent query rows observed at the same r shifts.
   The formulas apply to a signed or indicator weight on the silent set.
   All normalizing factors have been cleared. -/
namespace SharedFailureMaskMoments
open Finset

variable {V : Type*} [Fintype V] [AddCommGroup V]

def batch (w : V → ℚ) (r : ℕ) (a : Fin r → V) (u : V) :=
  ∏ j, w (u+a j)

theorem pair (w : V → ℚ) (r : ℕ) (u h : V) :
    (∑ a, batch w r a u * batch w r a (u+h)) =
      (∑ v, w v * w (v+h))^r := by
  rw [← Equiv.sum_comp (Equiv.addLeft u) (fun v => w v * w (v+h)), Fintype.sum_pow]
  refine sum_congr rfl fun a _ => ?_
  unfold batch
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by simp [add_right_comm u h (a j)]

theorem twoRows (w : V → ℚ) (r : ℕ) :
    (∑ a, (∑ u, batch w r a u)^2) =
      (Fintype.card V : ℚ) * ∑ h, (∑ v, w v * w (v+h))^r := by
  simp_rw [pow_two, Finset.sum_mul]
  rw [sum_comm]
  have term (u : V) :
      (∑ a, batch w r a u * ∑ v, batch w r a v) =
      ∑ h, (∑ v, w v * w (v+h))^r := by
    have shift (a : Fin r → V) : (∑ v, batch w r a v) = ∑ h, batch w r a (u+h) :=
      (Equiv.sum_comp (Equiv.addLeft u) (batch w r a)).symm
    simp_rw [shift, Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun h _ => pair w r u h
  simp [term]

#print axioms pair
#print axioms twoRows
end SharedFailureMaskMoments
