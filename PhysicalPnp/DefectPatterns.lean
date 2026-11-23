import PhysicalPnp.HistoryCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Batteries.Tactic.OpenPrivate

/-! The local defects of an output-unconstrained verifier history in error coordinates. -/

namespace PhysicalPnp.Verification

private def relabel {S : Type} [DecidableEq S] (ref : S) {t : ℕ} (expected actual : Window S t) :
    Window S t :=
  let values := windowValues S t
  values.symm (fun i => Equiv.swap (values expected i) ref (values actual i))

private theorem relabel_value {S : Type} [DecidableEq S] (ref : S) {t : ℕ} (expected actual : Window S t)
    (i : Fin (2 * t + 1)) :
    windowValues S t (relabel ref expected actual) i =
      Equiv.swap (windowValues S t expected i) ref (windowValues S t actual i) := by simp [relabel]

@[simp] private theorem relabel_twice {S : Type} [DecidableEq S] (ref : S) {t : ℕ}
    (expected actual : Window S t) : relabel ref expected (relabel ref expected actual) = actual := by
  apply (windowValues S t).injective
  funext i
  simp only [relabel_value, Equiv.swap_apply_self]

private def encodeErrors {S : Type} [DecidableEq S] (ref : S) (rule : Rule S) :
    {t : ℕ} → Window S t → History S t → History S t
  | _, expected, .finish row => .finish (relabel ref expected row)
  | _, expected, .earlier row rest =>
    .earlier (relabel ref expected row) (encodeErrors ref rule (nextWindow rule row) rest)

private def decodeErrors {S : Type} [DecidableEq S] (ref : S) (rule : Rule S) :
    {t : ℕ} → Window S t → History S t → History S t
  | _, expected, .finish code => .finish (relabel ref expected code)
  | _, expected, .earlier code rest =>
    let row := relabel ref expected code
    .earlier row (decodeErrors ref rule (nextWindow rule row) rest)

/-- One error symbol per cell, with no restriction from previous errors or the local rule. -/
def errorCoordinates {S : Type} [DecidableEq S] (ref : S) (rule : Rule S)
    {t : ℕ} (expected : Window S t) : History S t ≃ (Position t → S) :=
  let e : History S t ≃ History S t := {
    toFun := encodeErrors ref rule expected
    invFun := decodeErrors ref rule expected
    left_inv := fun h => by induction h <;> simp_all [encodeErrors, decodeErrors]
    right_inv := fun h => by induction h <;> simp_all [encodeErrors, decodeErrors]
  }
  e.trans (historyValues S t)

private def rowFlag {S : Type} [DecidableEq S] {t : ℕ} (expected actual : Window S t)
    (i : Fin (2 * t + 1)) : Bool := decide (windowValues S t actual i ≠ windowValues S t expected i)

/-- True exactly at failed initial pins and failed updates, in their original positions. -/
def defectPattern {S : Type} [DecidableEq S] (rule : Rule S) :
    {t : ℕ} → Window S t → History S t → Position t → Bool
  | 0, expected, .finish row => rowFlag expected row
  | _ + 1, expected, .earlier row rest =>
    Sum.elim (rowFlag expected row) (defectPattern rule (nextWindow rule row) rest)

private theorem row_flag_eq {S : Type} [DecidableEq S] (ref : S) {t : ℕ} (expected row : Window S t)
    (i : Fin (2 * t + 1)) :
    rowFlag expected row i = decide (windowValues S t (relabel ref expected row) i ≠ ref) := by
  simp [relabel_value, Equiv.swap_apply_eq_iff, rowFlag]

theorem defectPattern_eq {S : Type} [DecidableEq S] (ref : S) (rule : Rule S) {t : ℕ}
    (expected : Window S t) (h : History S t) (i : Position t) :
    defectPattern rule expected h i = decide (errorCoordinates ref rule expected h i ≠ ref) := by
  induction h with
  | finish row => exact row_flag_eq ref expected row i
  | earlier row rest ih =>
    cases i with
    | inl j => exact row_flag_eq ref expected row j
    | inr j => exact ih _ j

/-- Changing the boundary and the rule gives a bijection preserving *every* failed position. -/
theorem pattern_preserving_equiv {S : Type} [DecidableEq S] (ref : S) {t : ℕ}
    (rule₁ rule₂ : Rule S) (row₁ row₂ : Window S t) :
    ∃ e : History S t ≃ History S t,
      ∀ h, defectPattern rule₂ row₂ (e h) = defectPattern rule₁ row₁ h := by
  refine ⟨(errorCoordinates ref rule₁ row₁).trans (errorCoordinates ref rule₂ row₂).symm, ?_⟩
  intro h
  funext i
  simp only [defectPattern_eq ref, Equiv.trans_apply, Equiv.apply_symm_apply]

section Count

open private mismatches from PhysicalPnp.Verification

private theorem mismatches_ofFn {S : Type} [DecidableEq S] {n : ℕ} (a b : Fin n → S) :
    mismatches (List.ofFn a) (List.ofFn b) = ∑ i, if a i = b i then 0 else 1 := by
  induction n with
  | zero => simp [mismatches]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, Fin.sum_univ_succ]
    simp only [mismatches, ih]

private theorem row_values_list {S : Type} {t : ℕ} (r : Window S t) :
    List.ofFn (windowValues S t r) = r.val := by
  change List.ofFn (List.Vector.get _) = _
  rw [← List.Vector.toList_ofFn, List.Vector.ofFn_get]
  rfl

private theorem row_defects {S : Type} [DecidableEq S] {t : ℕ} (expected row : Window S t) :
    mismatches row.val expected.val = ∑ i, if rowFlag expected row i then 1 else 0 := by
  have sum := mismatches_ofFn (windowValues S t row) (windowValues S t expected)
  rw [row_values_list, row_values_list] at sum
  simpa [rowFlag, ite_not] using sum

theorem defects_eq_sum_flags {S : Type} [DecidableEq S] (rule : Rule S) {t : ℕ}
    (row : Window S t) (h : History S t) :
    defects rule row h = ∑ i, if defectPattern rule row h i then 1 else 0 := by
  induction h with
  | finish actual => exact row_defects row actual
  | @earlier t actual rest ih =>
    change mismatches actual.val row.val + defects rule (nextWindow rule actual) rest =
      ∑ i : Fin (2 * (t + 1) + 1) ⊕ Position t, _
    rw [Fintype.sum_sum_type, row_defects, ih]
    rfl

end Count

private theorem sum_symbols {S R : Type} [Fintype S] [DecidableEq S] [CommSemiring R]
    (ref : S) (w : Bool → R) :
    (∑ a : S, w (decide (a ≠ ref))) = w false + (Fintype.card S - 1 : ℕ) * w true := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ref)]
  simp only [ne_eq, not_true_eq_false, decide_false]
  congr 1
  calc
    _ = ∑ _a ∈ Finset.univ.erase ref, w true := by
      apply Finset.sum_congr rfl
      intro a ha
      simp [Finset.ne_of_mem_erase ha]
    _ = _ := by simp [Finset.card_erase_of_mem, nsmul_eq_mul]

/-- Each position can have its own weight for success and failure. Finite sums
over histories factor across cell positions, including for irreversible rules. -/
theorem defect_product {S R : Type} [Fintype S] [DecidableEq S] [CommSemiring R]
    (ref : S) (rule : Rule S) {t : ℕ} (row : Window S t) (w : Position t → Bool → R) :
    (∑ h : History S t, ∏ i, w i (defectPattern rule row h i)) =
      ∏ i, (w i false + (Fintype.card S - 1 : ℕ) * w i true) := by
  classical
  let e := errorCoordinates ref rule row
  calc
    _ = ∑ f : Position t → S, ∏ i, w i (decide (f i ≠ ref)) :=
      Fintype.sum_equiv e _ _ (fun h => by simp only [defectPattern_eq ref]; rfl)
    _ = ∏ i, ∑ a : S, w i (decide (a ≠ ref)) :=
      (Fintype.prod_sum (fun (i : Position t) (a : S) => w i (decide (a ≠ ref)))).symm
    _ = _ := by simp only [sum_symbols]

private theorem mask_indicator {I : Type} [Fintype I] (a b : I → Bool) :
    (∏ i, if a i = b i then (1 : ℕ) else 0) = if a = b then 1 else 0 := by
  classical
  by_cases same : a = b
  · simp [same]
  · have differs : ∃ i, a i ≠ b i := by simpa [funext_iff] using same
    obtain ⟨i, hi⟩ := differs
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)).trans (if_neg same).symm

/-- A particular spatial pattern with k failed checks has (q−1)^k histories. -/
theorem pattern_multiplicity {S : Type} [Fintype S] [DecidableEq S]
    (ref : S) (rule : Rule S) {t : ℕ} (row : Window S t) (mask : Position t → Bool) :
    Fintype.card {h : History S t // defectPattern rule row h = mask} =
      (Fintype.card S - 1) ^ (Finset.univ.filter fun i => mask i = true).card := by
  classical
  let w (i : Position t) (b : Bool) : ℕ := if b = mask i then 1 else 0
  have wMatches (h : History S t) :
      (∏ i, w i (defectPattern rule row h i)) = if defectPattern rule row h = mask then 1 else 0 :=
    mask_indicator _ _
  have wChoices (i : Position t) :
      w i false + (Fintype.card S - 1) * w i true = if mask i then Fintype.card S - 1 else 1 := by
    cases h : mask i <;> simp [w, h]
  have eq : (∑ h, ∏ i, w i (defectPattern rule row h i)) =
      ∏ i, (w i false + (Fintype.card S - 1) * w i true) := defect_product ref rule row w
  simp only [wMatches, wChoices] at eq
  simpa [Fintype.card_subtype, Finset.prod_ite] using eq

/-- Uniform single-violation weight. The desired top row has soft pins. The
observer's output is free, so the extra output term of `energy` is omitted. -/
theorem free_output_partition {S R : Type} [Fintype S] [DecidableEq S] [CommSemiring R]
    (ref : S) (rule : Rule S) {t : ℕ} (row : Window S t) (z : R) :
    (∑ h : History S t, z ^ defects rule row h) =
      (1 + (Fintype.card S - 1 : ℕ) * z) ^ ((t + 1) ^ 2) := by
  classical
  let w (_i : Position t) (b : Bool) := if b then z else 1
  calc
    _ = ∑ h : History S t, ∏ i, w i (defectPattern rule row h i) := by
      apply Finset.sum_congr rfl
      intro h _
      rw [defects_eq_sum_flags, ← Finset.prod_pow_eq_pow_sum]
      apply Finset.prod_congr rfl
      intro i _
      cases defectPattern rule row h i <;> simp [w]
    _ = _ := by simpa [w] using defect_product ref rule row w

private theorem weight_in_coordinates {S R : Type} [DecidableEq S] [CommSemiring R]
    (ref : S) (rule : Rule S) {t : ℕ} (row : Window S t) (z : R) (h : History S t) :
    z ^ defects rule row h = ∏ i, if errorCoordinates ref rule row h i = ref then 1 else z := by
  rw [defects_eq_sum_flags, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [defectPattern_eq ref]
  by_cases ok : errorCoordinates ref rule row h i = ref <;> simp [ok]

/-- Restoring the output penalty leaves an explicit weighted event in independently
chosen error symbols. Reconstructing the observer's actual output can depend on the rule. -/
theorem output_pinned_partition {S R : Type} [Fintype S] [DecidableEq S] [CommRing R]
    (ref : S) (rule : Rule S) {t : ℕ} (row : Window S t) (read : S → Bool) (b : Bool) (z : R) :
    (∑ h : History S t, z ^ energy rule row read b h) =
      z * (1 + (Fintype.card S - 1 : ℕ) * z) ^ ((t + 1) ^ 2) +
      (1 - z) * ∑ f : Position t → S,
        if ((errorCoordinates ref rule row).symm f).finalRow.val.map read = [b] then
          ∏ i, (if f i = ref then 1 else z) else 0 := by
  let e := errorCoordinates ref rule row
  have aligned :
      (∑ h : History S t, if h.finalRow.val.map read = [b] then z ^ defects rule row h else 0) =
      ∑ f : Position t → S, if (e.symm f).finalRow.val.map read = [b] then
        ∏ i, (if f i = ref then 1 else z) else 0 := by
    apply Fintype.sum_equiv e
    intro h
    rw [Equiv.symm_apply_apply, weight_in_coordinates ref]
  rw [← free_output_partition ref rule row, ← aligned, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro h _
  by_cases out : h.finalRow.val.map read = [b]
  · simp [energy, out]; ring
  · simp [energy, out, pow_succ, mul_comm]

end PhysicalPnp.Verification
