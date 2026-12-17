import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
Counting a single potential dependence among several streams of running
bits, including the original print's independent shares. On a fixed set
of nonzero coefficients in one inner mask, expose one raw row on the
selected prefix names last. Its positions in the relation are triangular.
-/

namespace LinkedPrefixRank

variable {I A K : Type} [LinearOrder I] [Fintype I] [Fintype A] [Fintype K]
  [AddCommGroup K]

def suffix (x : I → K) (i : I) : K :=
  x i + ∑ j ∈ Finset.univ.filter (i < ·), x j

omit [Fintype K] in
theorem determined : Function.Injective (suffix (I := I) (K := K)) := by
  classical
  intro x y h
  funext j
  by_contra hj
  let s := Finset.univ.filter (fun i => x i ≠ y i)
  have hs : s.Nonempty := ⟨j, by simp [s, hj]⟩
  let i := s.max' hs
  have hi : x i ≠ y i := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have e : (∑ l ∈ Finset.univ.filter (i < ·), x l)
      = ∑ l ∈ Finset.univ.filter (i < ·), y l := by
    apply Finset.sum_congr rfl
    intro l hl
    by_contra he
    have hm : l ∈ s := by simp [s, he]
    exact (not_lt_of_ge (Finset.le_max' s l hm)) (Finset.mem_filter.mp hl).2
  have v := congrFun h i
  simp only [suffix, e] at v
  exact hi (add_right_cancel v)

/-- The rest of the randomness can include skipped positions. -/
theorem fixedMask (rest : A → I → K) (bad : Finset (A × (I → K)))
    (eq : ∀ a ∈ bad, suffix a.2 = rest a.1) :
    bad.card * Fintype.card K ^ Fintype.card I ≤ Fintype.card (A × (I → K)) := by
  classical
  have h : Function.Injective (fun a : ↥bad => a.val.1) := by
    intro a b he
    change a.val.1 = b.val.1 at he
    have c := (eq a.val a.property).trans (congrArg rest he)
    exact Subtype.ext (Prod.ext he (determined (c.trans (eq b.val b.property).symm)))
  have t := Fintype.card_le_of_injective _ h
  rw [Fintype.card_coe] at t
  rw [Fintype.card_prod, Fintype.card_fun]
  exact Nat.mul_le_mul_right _ t

/-- Exact count bound with the support of a fair inner row left random.
    With N independent residual choices there are N * 4^w trials. -/
theorem randomMask {J : Type} [DecidableEq J]
    (s : Finset J) (N : ℕ) (bad : Finset J → ℕ)
    (h : ∀ t ∈ s.powerset, bad t * 2 ^ t.card ≤ N * 2 ^ s.card) :
    ∑ t ∈ s.powerset, bad t ≤ N * 3 ^ s.card := by
  calc
    _ ≤ ∑ t ∈ s.powerset, N * (1 ^ t.card * 2 ^ (s.card - t.card)) := by
      apply Finset.sum_le_sum
      intro t ht
      have e := Finset.card_le_card (Finset.mem_powerset.mp ht)
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ t.card by exact Nat.two_pow_pos _)
      rw [one_pow, one_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel e]
      exact h t ht
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_pow_mul_eq_add_pow]

#print axioms determined
#print axioms fixedMask
#print axioms randomMask
end LinkedPrefixRank
