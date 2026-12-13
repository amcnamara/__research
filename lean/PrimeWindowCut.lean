import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.ModEq

namespace PrimeWindowCut
open Finset

variable {V E : Type} [DecidableEq V]

def edge (src dst : E → V) (f : E → ℤ) (v : V) (e : E) : ℤ :=
  (if src e = v then f e else 0) - (if dst e = v then f e else 0)

theorem lift (p a b : ℤ) (hp : 17 ≤ p)
    (lo : -8 ≤ a) (hi : a ≤ 8) (bound : -8 ≤ b ∧ b ≤ 8)
    (eq : a ≡ b [ZMOD p]) : a = b := by
  have h : p ∣ b-a := eq.dvd
  by_cases lt : 0 < b-a
  · have := Int.le_of_dvd lt h
    omega
  by_cases gt : 0 < -(b-a)
  · have := Int.le_of_dvd gt (Int.dvd_neg.mpr h)
    omega
  omega

theorem capacity (p : ℤ) (hp : 17 ≤ p) (I : Finset E) (S : Finset V)
    (src dst : E → V) (f : E → ℤ) (b : V → ℤ)
    (degree : ∀ v ∈ S, (I.filter fun e => src e = v ∨ dst e = v).card ≤ 4)
    (bounds : ∀ e ∈ I, -2 ≤ f e ∧ f e ≤ 2)
    (range_b : ∀ v ∈ S, -8 ≤ b v ∧ b v ≤ 8)
    (demand : ∀ v ∈ S, (∑ e ∈ I, edge src dst f v e) ≡ b v [ZMOD p]) :
    (∑ v ∈ S, b v) ≤
      2 * ((I.filter fun e => ¬(src e ∈ S ↔ dst e ∈ S)).card : ℤ) := by
  have point (v : V) (hv : v ∈ S) :
      b v = ∑ e ∈ I, edge src dst f v e := by
    let k (e : E) : ℤ := if src e = v ∨ dst e = v then 2 else 0
    have kk : ∑ e ∈ I, k e ≤ 8 := by
      unfold k
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      have := degree v hv
      omega
    have pp (e : E) (he : e ∈ I) :
        -k e ≤ edge src dst f v e ∧ edge src dst f v e ≤ k e := by
      have := bounds e he
      unfold k edge
      by_cases a : src e = v <;> by_cases d : dst e = v <;> simp [a, d] <;> omega
    have low := sum_le_sum (s := I) fun e he => (pp e he).1
    rw [sum_neg_distrib] at low
    exact (lift p _ _ hp (by omega) (le_trans (sum_le_sum fun e he => (pp e he).2) kk)
      (range_b v hv) (demand v hv)).symm
  rw [sum_congr rfl point, sum_comm]
  have across (e : E) (he : e ∈ I) :
      (∑ v ∈ S, edge src dst f v e) ≤
        if ¬(src e ∈ S ↔ dst e ∈ S) then (2 : ℤ) else 0 := by
    unfold edge
    rw [sum_sub_distrib, sum_ite_eq, sum_ite_eq]
    have := bounds e he
    by_cases a : src e ∈ S <;> by_cases d : dst e ∈ S <;> simp [a, d] <;> omega
  have bd := sum_le_sum across
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm] at bd
  exact bd

end PrimeWindowCut

#print axioms PrimeWindowCut.lift
#print axioms PrimeWindowCut.capacity
