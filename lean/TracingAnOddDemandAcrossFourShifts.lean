import Mathlib

/-! Taking a trace over the binary field, then pricing the observed coset in ℝ. -/
namespace TracingAnOddDemandAcrossFourShifts

def missed (a b c : Bool) := !(a || b || c)

theorem oddTrace (a b c : Bool) :
    xor (xor (missed a b c) (missed (!a) (!b) c))
        (xor (missed (!a) b (!c)) (missed a (!b) (!c))) =
        !(xor (xor a b) c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem equalTrace (a b c : Bool) :
    xor (xor (missed a b c) (missed (!a) (!b) c))
        (xor (missed a b (!c)) (missed (!a) (!b) (!c))) =
        !(xor a b) := by
  cases a <;> cases b <;> cases c <;> decide

open Finset
variable {X J : Type} [Fintype X] [Fintype J]

/-- v is the trace as an integer valued table lifted to ℝ. h is the selected
four-element coset. kernel sums the six (or three) character products. -/
theorem price [DecidableEq X] (v h : X → ℝ) (w : J → X → ℝ) (s : X)
    (zero : v s = 0) (K : ℝ)
    (kernel : ∀ x, ∑ j, w j s * w j x =
      (if x = s then K else 0) - K / 4 * h x) :
    ∑ j, w j s * (∑ x, w j x * v x) =
      -(K / 4) * ∑ x, h x * v x := by
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, kernel, sub_mul]
  simp [sum_sub_distrib, ite_mul, zero, mul_assoc, mul_sum]

omit [Fintype X] in
/-- Each weight can depend on the graph coefficients, but for each
graph choice Parseval bounds the sum of squares over the fresh rows. -/
theorem exposure (I : Finset X) (e : X → ℝ) (coeff : X → J → ℝ)
    (k : ℝ)
    (bound : ∀ x ∈ I, e x ≤ -4 * ∑ j, coeff x j)
    (energy : ∑ x ∈ I, ∑ j, (coeff x j)^2 ≤ k)
    (nonneg : 0 ≤ ∑ x ∈ I, e x) :
    (∑ x ∈ I, e x)^2 ≤ 16 * I.card * Fintype.card J * k := by
  have b := sum_le_sum bound
  rw [← mul_sum] at b
  have first : (∑ x ∈ I, e x)^2 ≤ (-4 * ∑ x ∈ I, ∑ j, coeff x j)^2 := by gcongr
  have c := sum_mul_sq_le_sq_mul_sq (I ×ˢ (univ : Finset J))
      (fun _ => (1:ℝ)) (fun p => coeff p.1 p.2)
  simp only [one_mul, one_pow, sum_const, card_product, card_univ,
    nsmul_eq_mul, Nat.cast_mul, mul_one, sum_product] at c
  rw [mul_pow] at first
  calc
    _ ≤ _ := first
    _ ≤ (-4:ℝ)^2 * ((I.card * (Fintype.card J : ℝ)) * k) := by
      gcongr
      exact c.trans (by gcongr)
    _ = _ := by ring

#print axioms oddTrace
#print axioms equalTrace
#print axioms price
#print axioms exposure

end TracingAnOddDemandAcrossFourShifts
