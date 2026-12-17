import Mathlib

namespace MeasuringTheFirstChangedCountBit
open Finset

/-- For a selected list of monomials, intersect the residual flat with all
    their variables set to one. The required divisibility of the resulting
    count uses one new variable per term plus a shared allowance per block. -/
theorem restrictedSum {I K Y : Type} [DecidableEq K]
    (terms : Finset I) (flat : Finset Y) (block : I → K) (extra : K → ℕ)
    (mono : I → Y → ℤ) (r u : ℕ)
    (inter : ∀ s ⊆ terms,
      (2 : ℤ) ^ (r - (s.card + ∑ j ∈ s.image block, extra j)) ∣
        ∑ y ∈ flat, ∏ i ∈ s, mono i y)
    (short : ∀ a : Finset K, a.card ≤ u → u + ∑ j ∈ a, extra j < r) :
    (2 : ℤ) ^ (u+1) ∣ ∑ y ∈ flat, ∏ i ∈ terms, (1 + (-2) * mono i y) := by
  simp_rw [prod_one_add]
  rw [sum_comm]
  apply dvd_sum
  intro s hs
  simp_rw [prod_mul_distrib, prod_const]
  rw [← mul_sum]
  let w := ∑ j ∈ s.image block, extra j
  have le : u+1 ≤ s.card + (r - (s.card+w)) := by
    by_cases h : s.card ≤ u
    · have bound : u+w < r := short _ (card_image_le.trans h)
      omega
    · omega
  refine (pow_dvd_pow (2 : ℤ) le).trans ?_
  rw [pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (show (2 : ℤ) ∣ -2 by norm_num) _)
    (inter s (mem_powerset.mp hs))

/-- Inversion can have a power of two denominator. If the only possible
    lowest-order contribution has value bit times 2^level up to sign,
    the first observed digit survives exactly. -/
theorem firstBit {I : Type} [DecidableEq I] (indices : Finset I)
    (chosen : I) (inList : chosen ∈ indices) (contrib : I → ℤ)
    (shift level denominator : ℕ) (count bit : ℤ)
    (balance : level+1 = denominator+shift)
    (inversion : (2 : ℤ)^denominator * count = 2 * ∑ i ∈ indices, contrib i)
    (off : ∀ i ∈ indices, i ≠ chosen → (2 : ℤ)^(level+1) ∣ contrib i)
    (hit : (2 : ℤ)^(level+1) ∣ contrib chosen - 2^level * bit) :
    ∃ a : ℤ, count = 2^shift * (bit + 2*a) := by
  have tail : (2 : ℤ)^(level+1) ∣ ∑ i ∈ indices.erase chosen, contrib i := by
    apply dvd_sum
    exact fun i hi => off i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  obtain ⟨b, hb⟩ := tail
  obtain ⟨c, hc⟩ := hit
  rw [← add_sum_erase indices contrib inList, hb, sub_eq_iff_eq_add.mp hc] at inversion
  refine ⟨b+c, ?_⟩
  apply mul_left_cancel₀ (show (2 : ℤ)^denominator ≠ 0 by positivity)
  rw [inversion, ← mul_assoc ((2 : ℤ)^denominator), ← pow_add, ← balance, pow_succ]
  ring

#print axioms restrictedSum
#print axioms firstBit

end MeasuringTheFirstChangedCountBit
