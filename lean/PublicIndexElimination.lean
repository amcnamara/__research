import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! A failed deletion of one candidate prefix reveals, existentially, all the
bits of its index. The orientation of each reader is unknown. An initial
index with both bit values aligns the surviving readers and supplies both
references. Lower and upper bounds on the block counts are derived here.
The construction of the trial inputs and the bound on search time are separate. -/

namespace PublicIndexElimination
open Finset

variable {I J Q : Type}

/-- Choose the lightest index even when the responses cover short lists. -/
theorem lightest (A : Finset I) (B : Finset J) (hne : B.Nonempty)
    (w : I → ℕ) (hit : I → J → Prop) [∀ i j, Decidable (hit i j)]
    (L : ℕ) (short : ∀ i ∈ A, (B.filter (hit i)).card ≤ L) :
    ∃ j ∈ B, B.card * (∑ i ∈ A with hit i j, w i) ≤ L * ∑ i ∈ A, w i := by
  let f := fun j => ∑ i ∈ A with hit i j, w i
  obtain ⟨j, hj, small⟩ := exists_min_image B f hne
  refine ⟨j, hj, ?_⟩
  calc
    B.card * f j = ∑ _k ∈ B, f j := by simp
    _ ≤ ∑ k ∈ B, f k := sum_le_sum small
    _ = ∑ i ∈ A, (B.filter (hit i)).card * w i := by
      simp only [f, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_filter]
      simp
    _ ≤ ∑ i ∈ A, L * w i := sum_le_sum fun i hi => Nat.mul_le_mul_right _ (short i hi)
    _ = _ := (mul_sum _ _ _).symm

/-- If no index remains live after a single loss of viability, every
extension previously possible is in the removed part. -/
theorem exclusive {W : Type} (alive removed : W → Prop)
    (was : ∃ w, alive w) (now : ¬ ∃ w, alive w ∧ ¬ removed w) :
    (∃ w, alive w ∧ removed w) ∧ ∀ w, alive w → removed w := by
  have all : ∀ w, alive w → removed w := fun w h => by
    by_contra hn
    exact now ⟨w, h, hn⟩
  obtain ⟨w, h⟩ := was
  exact ⟨⟨w, h, all w h⟩, all⟩

variable (read : I → Q → Bool) (label : Q → Bool) (forced : Finset Q)

def survivors (R : Finset I) (q₀ : Q) (S : Finset Q) : Finset I :=
  R.filter fun i => ∀ q ∈ S, (read i q != read i q₀) = label q

def refineStep (A : Finset I) : Prop :=
  ∀ R ⊆ A, ∀ q₀ ∈ forced, ∀ t : ℕ, 0 < R.card → R.card < 2^t →
    ∃ k ∈ Icc 1 t, ∃ S ⊆ forced,
      S.card ≤ k ∧ 2^k * (survivors read label R q₀ S).card ≤ R.card

theorem mismatch {i : I} {q₀ q₁ q : Q} {S : Finset Q}
    (lo : q₀ ∈ S) (hi : q₁ ∈ S) (hq : q ∈ S)
    (a : label q₀ = false) (b : label q₁ = true)
    (bad : (read i q != read i q₀) ≠ label q) :
    ∃ u ∈ S, ∃ v ∈ S, label u ≠ label v ∧ read i u = read i v := by
  by_cases h : read i q = read i q₀
  · refine ⟨q, hq, q₀, lo, ?_, h⟩
    rw [a]
    exact Ne.symm (by simpa [h] using bad)
  by_cases h' : read i q₀ = read i q₁
  · exact ⟨q₀, lo, q₁, hi, by simp [a, b], h'⟩
  refine ⟨q, hq, q₁, hi, ?_, ?_⟩
  · rw [b]
    have e : (read i q != read i q₀) = true := by
      revert h
      cases read i q <;> cases read i q₀ <;> simp
    rw [e] at bad
    exact Ne.symm bad
  revert h h'
  cases read i q <;> cases read i q₀ <;> cases read i q₁ <;> simp

variable [DecidableEq Q]

theorem iterate {A : Finset I} (step : refineStep read label forced A)
    {q₀ : Q} (h₀ : q₀ ∈ forced) (t : ℕ) (R : Finset I) (sub : R ⊆ A)
    (sz : R.card < 2^t) :
    ∃ S ⊆ forced, S.card ≤ t ∧
      ∀ i ∈ R, ∃ q ∈ S, (read i q != read i q₀) ≠ label q := by
  induction t using Nat.strong_induction_on generalizing R with
  | h t ih =>
    by_cases pos : 0 < R.card
    · obtain ⟨k, hk, S, hs, sc, cost⟩ := step R sub q₀ h₀ t pos sz
      obtain ⟨a, b⟩ := mem_Icc.mp hk
      let U := survivors read label R q₀ S
      have small : U.card < 2^(t-k) := by
        by_contra! large
        have fail := (Nat.mul_le_mul_left (2^k) large).trans cost
        rw [← pow_add, Nat.add_sub_of_le b] at fail
        exact (Nat.not_le.mpr sz) fail
      obtain ⟨T, ht, tc, bad⟩ := ih (t-k) (by omega) U
        (Subset.trans (filter_subset _ _) sub) small
      refine ⟨S ∪ T, union_subset hs ht, ?_, ?_⟩
      · have := card_union_le S T
        omega
      intro i hi
      by_cases survived : i ∈ U
      · obtain ⟨q, hq, wrong⟩ := bad i survived
        exact ⟨q, mem_union_right _ hq, wrong⟩
      have e : ¬ ∀ q ∈ S, (read i q != read i q₀) = label q :=
        fun good => survived (mem_filter.mpr ⟨hi, good⟩)
      push_neg at e
      obtain ⟨q, hq, wrong⟩ := e
      exact ⟨q, mem_union_left _ hq, wrong⟩
    · have : R = ∅ := card_eq_zero.mp (by omega)
      exact ⟨∅, empty_subset _, by simp [this]⟩

theorem eliminate (g : ℕ) (A : Finset I) (hG : A.card ≤ 2^g)
    (initial : ∃ k m : ℕ, k ≤ g+2 ∧ 2^k < 4*m ∧
      ∃ S ⊆ forced, S.card ≤ k ∧ ∃ q₀ ∈ S, ∃ q₁ ∈ S,
      label q₀ = false ∧ label q₁ = true ∧
      m * (survivors read label A q₀ S).card ≤ A.card)
    (step : refineStep read label forced A) :
    ∃ S ⊆ forced, S.card ≤ g+2 ∧
      ∀ i ∈ A, ∃ u ∈ S, ∃ v ∈ S, label u ≠ label v ∧ read i u = read i v := by
  obtain ⟨k, m, hk, hm, S, hs, sc, z, hz, o, ho, lv, hv, cost⟩ := initial
  let U := survivors read label A z S
  have small : U.card < 2^(g+2-k) := by
    by_contra! large
    have fail : 2^(g+2) < 2^(g+2) := calc
      2^(g+2) = 2^k * 2^(g+2-k) := by rw [← pow_add, Nat.add_sub_of_le hk]
      _ < 4*m * 2^(g+2-k) := Nat.mul_lt_mul_of_pos_right hm (by positivity)
      _ ≤ 4*(m*U.card) := by rw [mul_assoc]; gcongr
      _ ≤ 4 * 2^g := Nat.mul_le_mul_left _ (cost.trans hG)
      _ = _ := by ring
    exact (Nat.lt_irrefl _) fail
  obtain ⟨T, ht, tc, bad⟩ :=
    iterate read label forced step (hs hz) _ U (filter_subset _ _) small
  refine ⟨S ∪ T, union_subset hs ht, ?_, ?_⟩
  · have := card_union_le S T
    omega
  intro i hi
  by_cases lived : i ∈ U
  · obtain ⟨q, hq, err⟩ := bad i lived
    exact mismatch read label (mem_union_left T hz) (mem_union_left T ho)
      (mem_union_right S hq) lv hv err
  · have e : ¬ ∀ q ∈ S, (read i q != read i z) = label q :=
      fun good => lived (mem_filter.mpr ⟨hi, good⟩)
    push_neg at e
    obtain ⟨q, hq, wrong⟩ := e
    exact mismatch read label (mem_union_left T hz) (mem_union_left T ho)
      (mem_union_left T hq) lv hv wrong

#print axioms lightest
#print axioms exclusive
#print axioms mismatch
#print axioms iterate
#print axioms eliminate

end PublicIndexElimination
