import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
A finite Gram argument for the sparse mask test.
The graph hypothesis below expresses that a vanishing cut
has vertex labels constant on the connected graph.
-/
namespace SignedClauseMoments

open Finset

variable {V I : Type*} [Fintype V] [DecidableEq V]

def occ (S : Finset V) (v : V) : Bool := decide (v ∈ S)

def sgn (b : Bool) : ℝ := if b then -1 else 1

/-- The three small shores cannot have a constant odd sum. -/
lemma three (a b c : Finset V) (v : V)
    (ha : a.card * 3 < Fintype.card V)
    (hb : b.card * 3 < Fintype.card V)
    (hc : c.card * 3 < Fintype.card V)
    (cut : ∀ w, (occ a v ^^ occ b v ^^ occ c v) =
                 (occ a w ^^ occ b w ^^ occ c w)) :
    sgn (occ a v) * sgn (occ b v) = sgn (occ c v) := by
  have p : ∃ w : V, w ∉ a ∪ b ∪ c := by
    by_contra! h
    have l : (univ : Finset V) ⊆ a ∪ b ∪ c := fun i _ => h i
    have t := card_le_card l
    rw [card_univ] at t
    linarith [card_union_le a b, card_union_le (a ∪ b) c]
  obtain ⟨w, hw⟩ := p
  simp only [mem_union, not_or] at hw
  have h := cut w
  have emp : (occ a w ^^ occ b w ^^ occ c w) = false := by
    simp [occ, hw.1.1, hw.1.2, hw.2]
  rw [emp] at h
  generalize occ a v = x, occ b v = y, occ c v = z at h ⊢
  cases x <;> cases y <;> cases z <;> simp_all [sgn]

variable [Fintype I]

/-- Use one representative of each class of nonorthogonal labels. -/
theorem positive (M : I → I → ℝ)
    (diag : ∀ i, M i i = 1)
    (sym : ∀ i j, M i j = M j i)
    (triangle : ∀ i j k, M i j ≠ 0 → M j k ≠ 0 → M i j * M j k = M i k)
    (x : I → ℝ) : 0 ≤ ∑ i, ∑ j, x i * x j * M i j := by
  classical
  let r : Setoid I := {
    r := fun i j => M i j ≠ 0
    iseqv := ⟨fun i => by simp [diag],
      fun {i j} a => by rw [sym]; exact a,
      fun {i j k} a b => by rw [← triangle _ _ _ a b]; exact mul_ne_zero a b⟩ }
  let q : I → Quotient r := Quotient.mk r
  let d := fun i => (q i).out
  have same : ∀ i j, d i = d j ↔ M i j ≠ 0 := by
    intro i j
    change _ ↔ r.r i j
    rw [← Quotient.eq]
    change _ ↔ q i = q j
    exact ⟨fun h => (Quotient.out_eq (q i)).symm.trans
      ((congrArg q h).trans (Quotient.out_eq (q j))), fun h => congrArg Quotient.out h⟩
  let w (i k : I) := if k = d i then x i * M i (d i) else 0
  have entry : ∀ i j, x i * x j * M i j = ∑ k, w i k * w j k := by
    intro i j
    by_cases h : d i = d j
    · have a : M i (d i) ≠ 0 :=
        Quotient.exact (show q i = q (d i) from (Quotient.out_eq (q i)).symm)
      have b : M (d i) j ≠ 0 := by
        rw [h]
        exact Quotient.exact (show q (d j) = q j from Quotient.out_eq (q j))
      have mul := triangle i (d i) j a b
      rw [← mul, sym (d i) j, h]
      simp [w, h]
      ring
    · have z : M i j = 0 := not_ne_iff.mp (fun t => h ((same i j).mpr t))
      simp [w, h, z, Ne.symm h]
  simp_rw [entry]
  simp_rw [show ∀ i, (∑ j, ∑ k, w i k * w j k) =
                       ∑ k, ∑ j, w i k * w j k from fun i => sum_comm]
  rw [sum_comm]
  apply sum_nonneg
  intro k _
  simp_rw [← mul_sum, ← sum_mul]
  exact mul_self_nonneg _

end SignedClauseMoments

#print axioms SignedClauseMoments.three
#print axioms SignedClauseMoments.positive
