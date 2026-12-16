import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

open scoped InnerProductSpace
open Finset

namespace ConflictColumn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The local sums for a chosen literal and its complement are mutually
orthogonal even across clouds. Compare either sum with the reference
occurrence of the same literal. -/
theorem agreement {h a b c d : E} {r : ℝ}
    (ab : ⟪a,b⟫_ℝ = 0) (ad : ⟪a,d⟫_ℝ = 0) (cb : ⟪c,b⟫_ℝ = 0)
    (cd : ⟪c,d⟫_ℝ = 0) (x : ‖(a+b)-h‖ ≤ r) (y : ‖(c+d)-h‖ ≤ r) :
    ‖a-c‖ ≤ 2*r := by
  have orth : ⟪a-c,b-d⟫_ℝ = 0 := by
    simp only [inner_sub_left, inner_sub_right, ab, ad, cb, cd, sub_zero]
  have t := norm_add_sq_eq_norm_sq_add_norm_sq_real orth
  have eq : a-c+(b-d) = ((a+b)-h) - ((c+d)-h) := by abel
  rw [eq] at t
  have m := (norm_sub_le ((a+b)-h) ((c+d)-h)).trans (add_le_add x y)
  rw [← two_mul] at m
  have u := norm_nonneg (a-c)
  have v := norm_nonneg (((a+b)-h) - ((c+d)-h))
  suffices ‖a-c‖ ≤ ‖((a+b)-h) - ((c+d)-h)‖ from this.trans m
  nlinarith [sq_nonneg ‖b-d‖]

/-- The two conflicting local options, from the two padded clauses,
have zero inner product. Transfer the bound to reference occurrences. -/
theorem incompatible {p q a b : E} {r : ℝ}
    (orth : ⟪a,b⟫_ℝ = 0) (pa : ‖p-a‖ ≤ 2*r) (qb : ‖q-b‖ ≤ 2*r)
    (hp : ‖p‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ⟪p,q⟫_ℝ ≤ 4*r := by
  have h := (le_abs_self _).trans (abs_real_inner_le_norm p (q-b))
  have k := (le_abs_self _).trans (abs_real_inner_le_norm (p-a) b)
  have l := (h.trans (mul_le_mul_of_nonneg_right hp (norm_nonneg _)))
  have m := (k.trans (mul_le_mul_of_nonneg_left hb (norm_nonneg _)))
  rw [inner_sub_right, one_mul] at l
  rw [inner_sub_left, orth, sub_zero, mul_one] at m
  linarith

/-- Pay at most one unit of total mass per colour, up to a term
quadratic in the number of vertices and linear in the vector error. -/
theorem column {ι : Type*} (S : Finset ι) (p : ι → E) (h : E)
    (unit : ⟪h,h⟫_ℝ = 1) (proj : ∀ i ∈ S, ⟪p i,p i⟫_ℝ = ⟪h,p i⟫_ℝ)
    {r : ℝ} (hr : 0 ≤ r)
    (pair : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ⟪p i,p j⟫_ℝ ≤ 4*r) :
    (∑ i ∈ S, ⟪h,p i⟫_ℝ) ≤ 1 + (S.card:ℝ)^2 * (4*r) := by
  classical
  have bound : ⟪∑ i ∈ S, p i, ∑ i ∈ S, p i⟫_ℝ ≤
      (∑ i ∈ S, ⟪h,p i⟫_ℝ) + (S.card:ℝ)^2 * (4*r) := by
    rw [sum_inner]
    calc
      _ ≤ ∑ i ∈ S, (⟪h,p i⟫_ℝ + (S.card:ℝ) * (4*r)) := by
        apply sum_le_sum
        intro i hi
        rw [inner_sum]
        calc
          _ ≤ ∑ j ∈ S, ((if i = j then ⟪h,p i⟫_ℝ else 0) + 4*r) := by
            apply sum_le_sum
            intro j hj
            split
            next eq => subst j; rw [proj i hi]; linarith
            next ne => rw [zero_add]; exact pair i hi j hj ne
          _ = _ := by simp [sum_add_distrib, hi]
      _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]; ring
  have t := real_inner_mul_inner_self_le h (∑ i ∈ S, p i)
  rw [unit, one_mul] at t
  have g := t.trans bound
  rw [inner_sum] at g
  nlinarith [sq_nonneg ((∑ i ∈ S, ⟪h,p i⟫_ℝ)-1)]

/-- Combine the chain lower bound and the conflict column upper bound.
The signed catalogue has v variables. -/
theorem shortage {v r total k q : ℝ} (v1 : 1 ≤ v) (hr : 0 ≤ r)
    (kq : k = q+1) (q0 : 0 ≤ q) (kv : k ≤ v)
    (demand : k - 7*k*q*r ≤ total)
    (supply : total ≤ q*(1 + k^2*(4*r))) :
    1 ≤ 11*v^3*r := by
  have h1 : k*q*r ≤ v^3*r := by
    apply mul_le_mul_of_nonneg_right _ hr
    calc
      k*q ≤ v*v := mul_le_mul kv (by linarith) q0 (by linarith)
      _ ≤ v^3 := by nlinarith [mul_nonneg (sq_nonneg v) (sub_nonneg.mpr v1)]
  have h2 : q*k^2*r ≤ v^3*r := by
    apply mul_le_mul_of_nonneg_right _ hr
    rw [show v^3 = v*v^2 by ring]
    exact mul_le_mul (by linarith) (by nlinarith) (sq_nonneg _) (by linarith)
  linarith

/-- The edge count perturbation in the monotone approximation can use
the number of clauses instead. One more requirement can increase the
computed theta value by slightly more than one. -/
theorem rounding {m n a b u v ε : ℝ}
    (order : m+1 ≤ n) (compare : b-a ≤ n-m) (err : 0 ≤ ε)
    (ea : |u-a| ≤ ε) (eb : |v-b| ≤ ε) :
    m-u+3*ε*m ≤ n-v+3*ε*n := by
  have l := (abs_le.mp ea).1
  have t := (abs_le.mp eb).2
  nlinarith

/-- Fix a threshold between perfect and separated instances. -/
theorem threshold {u m n a ε : ℝ}
    (m0 : 0 ≤ m) (mn : m ≤ n) (e0 : 0 < ε) (ea : |u-a| ≤ ε) :
    (m=a → m-u+3*ε*m < 8*ε*(n+1)) ∧
    (16*ε*(n+1) ≤ m-a → 8*ε*(n+1) < m-u+3*ε*m) := by
  obtain ⟨l,r⟩ := abs_le.mp ea
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

#print axioms agreement
#print axioms incompatible
#print axioms column
#print axioms shortage
#print axioms rounding
#print axioms threshold

end ConflictColumn
