import PhysicalPnp.SharingCircleSize
import Mathlib.Order.Interval.Finset.Nat

/-! Exact bit length of the sharing-circle output, computed by summing binary address widths. -/

namespace PhysicalPnp.SharingCircle.TapeLength

open private fee fixedFee file_bytes from PhysicalPnp.SharingCircleSize

private def addressCost (i : ℕ) :=
  105 + 18 * (4*i).size +
    12 * ((4*i+1).size + (4*i+2).size + (4*i+3).size)

private theorem digits_eq_size (i : ℕ) : SerializedCNFSize.digits i = i.size :=
  (SerializedCNFSize.digits_spec i).symm.trans (Nat.size_eq_bits_len i)

private theorem by_address (e p : Order n) :
    (word e p).length = 1 + ∑ i : Fin n, addressCost i.val := by
  let fixed (i : Fin n) :=
    24 + 3*(2*fee (data i) + fee (copy i) + 2*fee (left i) + 2*fee (right i))
  have split (i : Fin n) : fixedFee e i = fixed i + 3*fee (data (e i)) := by
    dsimp [fixedFee, fixed]
    ring
  have group (i : Fin n) : fixed i + 3*fee (data i) + 3*fee (copy i) = addressCost i.val := by
    simp only [fixed, fee, digits_eq_size, data, copy, left, right, addressCost]
    change 24 + 3*(2*(3+2*(0+4*i.val).size) + (3+2*(1+4*i.val).size) +
      2*(3+2*(2+4*i.val).size) + 2*(3+2*(3+4*i.val).size)) +
        3*(3+2*(0+4*i.val).size) + 3*(3+2*(1+4*i.val).size) = _
    rw [Nat.zero_add, Nat.add_comm 1 (4*i.val), Nat.add_comm 2 (4*i.val),
      Nat.add_comm 3 (4*i.val)]
    ring
  rw [file_bytes]
  simp_rw [split, ← group]
  rw [Finset.sum_add_distrib, Equiv.sum_comp e (fun i => 3*fee (data i))]
  simp only [Finset.sum_add_distrib]
  omega

private theorem corrected_cost (i : ℕ) :
    addressCost i + (if i=0 then 48 else 0) = 213 + 54*i.size := by
  by_cases h : i=0
  · subst i
    have small (a : ℕ) (lo : 2≤a) (hi : a<4) : a.size=2 :=
      Nat.le_antisymm (Nat.size_le.mpr hi) ((Nat.lt_size (m := 1)).mpr lo)
    norm_num [addressCost, small 2 (by decide) (by decide), small 3 (by decide) (by decide)]
  have two (a b : Bool) : (Nat.bit a (Nat.bit b i)).size = i.size+2 := by
    rw [Nat.size_bit (Nat.bit_ne_zero a (Nat.bit_ne_zero b h)), Nat.size_bit (Nat.bit_ne_zero b h)]
  have d0 := two false false
  have d1 := two true false
  have d2 := two false true
  have d3 := two true true
  simp only [Nat.bit_val, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at d0 d1 d2 d3
  rw [show 2*(2*i)=4*i by omega] at d0 d1
  rw [show 2*(2*i+1)=4*i+2 by omega] at d2 d3
  unfold addressCost
  rw [if_neg h, d0, d1, d2, d3]
  omega

/-- The first address has the empty binary spelling. All positive station numbers
contribute two further address bits for each of their four ports. -/
theorem length_by_width (e p : Order n) (positive : 0<n) :
    (word e p).length + 47 = 213*n + 54*(∑ i : Fin n, i.val.size) := by
  let z : Fin n := ⟨0,positive⟩
  have test (i : Fin n) : i.val=0 ↔ i=z := ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  have adjustment : (∑ i : Fin n, if i.val=0 then 48 else 0) = 48 := by
    simp_rw [test]
    simp
  calc
    (word e p).length + 47 = (∑ i : Fin n, addressCost i.val) + 48 := by rw [by_address]; omega
    _ = ∑ i : Fin n, (addressCost i.val + (if i.val=0 then 48 else 0)) := by
      rw [Finset.sum_add_distrib, adjustment]
    _ = 213*n + 54*(∑ i : Fin n, i.val.size) := by
      simp_rw [corrected_cost]
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm n 213]

/-- Count each bit position once for each integer that reaches it. -/
theorem digit_layers (n b : ℕ) (fits : n≤2^b) :
    (∑ i : Fin n, i.val.size) = ∑ j ∈ Finset.range b, (n-2^j) := by
  have bits (i : ℕ) (hi : i<n) :
      i.size = ∑ j ∈ Finset.range b, (if 2^j≤i then 1 else 0) := by
    have bound := Nat.size_le.mpr (hi.trans_le fits)
    have slots : (Finset.range b).filter (fun j => 2^j≤i) = Finset.range i.size := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, ← Nat.lt_size]
      omega
    rw [Finset.sum_boole, slots, Finset.card_range, Nat.cast_id]
  have layer (j : ℕ) :
      (∑ i ∈ Finset.range n, if 2^j≤i then 1 else 0) = n-2^j := by
    have slots : (Finset.range n).filter (fun i => 2^j≤i) = Finset.Ico (2^j) n := by
      ext i
      simp [and_comm]
    rw [Finset.sum_boole, slots, Nat.card_Ico, Nat.cast_id]
  rw [Fin.sum_univ_eq_sum_range Nat.size]
  calc
    ∑ i ∈ Finset.range n, i.size = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range b,
        (if 2^j≤i then 1 else 0) := Finset.sum_congr rfl (fun i hi => bits i (Finset.mem_range.mp hi))
    _ = _ := by rw [Finset.sum_comm]; simp_rw [layer]

/-- Exact bit count obtained with at most one summand per binary address position. -/
theorem length_by_layers (e p : Order n) (positive : 0<n) (b : ℕ) (fits : n≤2^b) :
    (word e p).length + 47 = 213*n + 54*(∑ j ∈ Finset.range b, (n-2^j)) := by
  rw [length_by_width e p positive, digit_layers n b fits]

end PhysicalPnp.SharingCircle.TapeLength
