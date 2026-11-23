import PhysicalPnp.SparseMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Size

/-! A table evaluator for membership in a sparse-moment parity mask.
The coefficient ring is the two-element field. -/

namespace PhysicalPnp.MomentMask

open Polynomial SparseMoments

abbrev F := ZMod 2

structure Measured (α : Type) where
  value : α
  fieldOps : ℕ

/-- The sum of the first `steps` products for coefficient `t`. Each iteration
reads two array entries and charges one field multiplication and one addition. -/
private def dot (a b : Array F) (t : ℕ) : ℕ → Measured F
  | 0 => ⟨0, 0⟩
  | i+1 =>
    let before := dot a b t i
    ⟨before.value + a.getD i 0 * b.getD (t-i) 0, before.fieldOps + 2⟩

private theorem dot_value (a b : Array F) (t steps : ℕ) :
    (dot a b t steps).value = ∑ i ∈ Finset.range steps, a.getD i 0 * b.getD (t-i) 0 := by
  induction steps with
  | zero => simp [dot]
  | succ i ih => simp only [dot, ih, Finset.sum_range_succ]

private theorem dot_ops (a b : Array F) (t steps : ℕ) : (dot a b t steps).fieldOps = 2*steps := by
  induction steps with
  | zero => rfl
  | succ i ih => simp [dot, ih, Nat.mul_succ]

/-- All coefficients of one truncated product are materialized before it
is reused. The cost is accumulated from the same computed dot products. -/
def convolution (D : ℕ) (a b : Array F) : Measured (Array F) :=
  let cells := Array.ofFn fun t : Fin (D+1) => dot a b t.val (t.val+1)
  ⟨cells.map Measured.value, (cells.toList.map Measured.fieldOps).sum⟩

def Represents (D : ℕ) (row : Array F) (p : Key) : Prop :=
  row.size = D+1 ∧ ∀ i ≤ D, row.getD i 0 = p.coeff i

theorem convolution_correct {D} {a b : Array F} {p q : Key}
    (ha : Represents D a p) (hb : Represents D b q) :
    Represents D (convolution D a b).value (p*q) := by
  refine ⟨by simp [convolution], ?_⟩
  intro t ht
  have fit : t < D+1 := by omega
  simp only [convolution, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_ofFn,
    fit, dite_true, coeff_mul]
  change (dot a b t (t+1)).value = _
  rw [dot_value, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) t]
  apply Finset.sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  exact congrArg₂ (· * ·) (ha.2 i (le.trans ht)) (hb.2 (t-i) ((Nat.sub_le ..).trans ht))

private theorem twice_sum (m : ℕ) : (∑ i : Fin m, 2*(i.val+1)) = m*(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last, ih]
    ring

theorem convolution_ops (D : ℕ) (a b : Array F) :
    (convolution D a b).fieldOps = (D+1)*(D+2) := by
  simp only [convolution, Array.toList_ofFn, List.map_ofFn, List.sum_ofFn, Function.comp_apply, dot_ops]
  exact twice_sum (D+1)

/-- Only the requested prefix of the input's coefficient vector is loaded. -/
def load {d} (x : Bits d) (D : ℕ) : Array F :=
  Array.ofFn fun i : Fin (D+1) => if h : i.val < d then (if x ⟨i.val, h⟩ then 1 else 0) else 0

private theorem load_correct {d} (x : Bits d) (D : ℕ) : Represents D (load x D) (encode x) := by
  refine ⟨by simp [load], ?_⟩
  intro i hi
  have fit : i < D+1 := by omega
  by_cases inside : i < d
  · simp [load, encode, fit, inside, Array.getElem?_ofFn]
  · simp [load, encode, fit, inside, Nat.le_of_not_gt inside, Array.getElem?_ofFn]

private def one (D : ℕ) : Array F :=
  Array.ofFn fun i : Fin (D+1) => if i.val = 0 then 1 else 0

private theorem one_correct (D : ℕ) : Represents D (one D) 1 := by
  refine ⟨by simp [one], ?_⟩
  intro i hi
  have fit : i < D+1 := by omega
  simp [one, coeff_one, fit, Array.getElem?_ofFn, eq_comm]

/-- In characteristic two, the square copies coefficient i to position 2i
and writes zero in every odd slot. No field operation is needed. -/
def square (D : ℕ) (a : Array F) : Array F :=
  Array.ofFn fun i : Fin (D+1) => if 2 ∣ i.val then a.getD (i.val/2) 0 else 0

theorem square_correct {D} {a : Array F} {p : Key} (ha : Represents D a p) :
    Represents D (square D a) (p^2) := by
  refine ⟨by simp [square], ?_⟩
  intro k hk
  have fit : k < D+1 := by omega
  have lower := ha.2 (k/2) ((Nat.div_le_self ..).trans hk)
  simp only [square, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, fit, dite_true,
    Option.getD_some, SparseMoments.square_coeff]
  by_cases even : 2 ∣ k <;> simp only [even, if_true, if_false]
  simpa only [Array.getD_eq_getD_getElem?] using lower

private def digitValue : List Bool → ℕ
  | [] => 0
  | b::bs => Nat.bit b (digitValue bs)

private theorem digitValue_bits (j : ℕ) : digitValue j.bits = j := by
  induction j using Nat.binaryRec' with
  | z => simp [digitValue]
  | f b j valid ih => rw [Nat.bits_append_bit j b valid]; simp [digitValue, ih]

/-- Binary powering traverses the stored digits from high to low. Each bit
uses a materialized square and each set bit uses one truncated convolution. -/
private def byDigits (D : ℕ) (base : Array F) : List Bool → Measured (Array F)
  | [] => ⟨one D, 0⟩
  | bit::rest =>
    let old := byDigits D base rest
    let squared := square D old.value
    if bit then
      let product := convolution D squared base
      ⟨product.value, old.fieldOps + product.fieldOps⟩
    else
      ⟨squared, old.fieldOps⟩

private theorem digits_correct {D} {base : Array F} {p : Key} (h : Represents D base p)
    (digits : List Bool) : Represents D (byDigits D base digits).value (p^digitValue digits) := by
  induction digits with
  | nil => simpa [byDigits, digitValue] using one_correct D
  | cons bit _ ih =>
    have sq := square_correct ih
    cases bit
    · simpa [byDigits, digitValue, Nat.bit, two_mul, pow_add, pow_two] using sq
    · simpa [byDigits, digitValue, Nat.bit, two_mul, pow_add, pow_succ] using convolution_correct sq h

private theorem digits_ops (D : ℕ) (base : Array F) (digits : List Bool) :
    (byDigits D base digits).fieldOps = digits.count true*((D+1)*(D+2)) := by
  induction digits with
  | nil => simp [byDigits]
  | cons bit bs ih =>
    cases bit <;> simp [byDigits, convolution_ops, ih, List.count_cons, Nat.succ_mul]

def powerRow {d} (x : Bits d) (j D : ℕ) : Measured (Array F) := byDigits D (load x D) j.bits

theorem powerRow_correct {d} (x : Bits d) (j D : ℕ) :
    Represents D (powerRow x j D).value ((encode x)^j) := by
  simpa [powerRow, digitValue_bits] using digits_correct (load_correct x D) j.bits

/-- Computing through degree D depends only on the corresponding prefix
of the input. The base row is built once before binary powering. -/
theorem powerRow_input_prefix {d} (x y : Bits d) (j D : ℕ)
    (same : ∀ i : Fin d, i.val ≤ D → x i = y i) : powerRow x j D = powerRow y j D := by
  have equal : load x D = load y D := by
    unfold load
    congr 1
    funext i
    by_cases h : i.val < d
    · simp [h, same ⟨i.val,h⟩ (Nat.le_of_lt_succ i.isLt)]
    · simp [h]
  simp only [powerRow, equal]

/-- This counts field additions and multiplications. Array loads, stores,
binary digit extraction and index arithmetic are outside this metric. -/
theorem powerRow_ops_exact {d} (x : Bits d) (j D : ℕ) :
    (powerRow x j D).fieldOps = j.bits.count true*((D+1)*(D+2)) :=
  digits_ops D (load x D) j.bits

theorem powerRow_ops {d} (x : Bits d) (j D : ℕ) :
    (powerRow x j D).fieldOps ≤ j.size*((D+1)*(D+2)) := by
  rw [powerRow_ops_exact, ← Nat.size_eq_bits_len]
  exact Nat.mul_le_mul_right _ List.count_le_length

def member {d} (x : Bits d) (j k : ℕ) : Bool := decide ((powerRow x j k).value.getD k 0 ≠ 0)

theorem row_mask {d} (x : Bits d) (j D : ℕ) {k : ℕ} (hk : k ≤ D) :
    (powerRow x j D).value.getD k 0 ≠ 0 ↔ x ∈ SparseMoments.mask d j k := by
  simp only [SparseMoments.mask, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [(powerRow_correct x j D).2 k hk]

theorem member_mask {d} (x : Bits d) (j k : ℕ) :
    member x j k = true ↔ x ∈ SparseMoments.mask d j k := by
  simpa only [member, decide_eq_true_eq] using row_mask x j k (Nat.le_refl _)

/-- One row for each j computes every queried coefficient k ≤ d*r for
one candidate x in the sparse-promise mask family. -/
theorem all_rows_ops {d} (x : Bits d) (r : ℕ) :
    (∑ j : Fin r, (powerRow x j.val (d*r)).fieldOps) ≤ r*(r.size*((d*r+1)*(d*r+2))) := by
  calc
    _ ≤ ∑ _ : Fin r, r.size*((d*r+1)*(d*r+2)) := by
      apply Finset.sum_le_sum
      intro j _
      exact (powerRow_ops x j.val (d*r)).trans
        (Nat.mul_le_mul_right _ (Nat.size_le_size j.isLt.le))
    _ = _ := by simp

end PhysicalPnp.MomentMask
