import Std

namespace CalibratedPrismPressure

set_option exponentiation.threshold 5000

/-- When the weight divided by the binomial weight decreases with rank,
each pair in the cleared conditional first moment has this sign. -/
theorem ordered_rank (i j a b : Nat) (ij : i ≤ j) (ba : b ≤ a) :
    i*a+j*b ≤ i*b+j*a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  have h := Nat.mul_le_mul_left k ba
  rw [Nat.add_mul, Nat.add_mul]
  omega

/-- The extrema of the five interior derivative polynomials at activity 3/4. -/
theorem subcritical : ∀ d : Fin 6, 1 ≤ d.val →
    1000*3*(d.val-1)^(d.val+1) ≤ 984*4*d.val^d.val := by decide

/-- A contraction by 249/250 over 4095 internal levels. -/
theorem reference_depth :
    10000*18*(249:Nat)^4095 < 250^4095 := by decide

def upper (j : Nat) : Nat :=
  match j with
  | 24 => 124
  | 25 => 132
  | 26 => 139
  | 27 => 147
  | 28 => 155
  | 29 => 163
  | 30 => 170
  | _  => 177

/-- The integrated error uses log(1+1/j) ≤ 1/j. The eight pointwise
caps come from the separate finite interval calculation. -/
def sumCaps (d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumCaps d n + upper (24+n) * (d/(24+n))

def denom : Nat := 24*25*26*27*28*29*30*31

theorem integral_budget :
    (∀ j : Fin 8, denom % (24+j.val) = 0) ∧
    2000 * sumCaps denom 8 < (2*45*1000 - 45*45) * denom := by decide

/-- Place all unclassified lengths into one interval of log width at
most .0465 m + 1.3. Fibonacci calibration grows by at least a constant
times exp(.47 j), losing at most one step at the left endpoint. -/
theorem sweep (m k : Nat) (h : 4700*(k-1) ≤ 465*m + 13000 + 4700) :
    20*k < 2*(m+976562)+1 := by omega

theorem ladder_gap :
    26*33 ≤ 25*35 ∧ 2^40 * (25:Nat)^768 < 26^768 := by decide

/-- Combining the midpoint radius, thermal tail and dyadic coin. -/
theorem quarter :
    499*2*65536 + 65536 + 4000 < (1000:Nat)*65536 := by decide

#print axioms ordered_rank
#print axioms subcritical
#print axioms reference_depth
#print axioms integral_budget
#print axioms sweep
#print axioms ladder_gap
#print axioms quarter

end CalibratedPrismPressure
