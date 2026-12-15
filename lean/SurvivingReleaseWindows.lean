import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

/- The growing arithmetic graph has nine distinct incidences per
   vertex, even if some connect the same two vertices. The assumptions
   on inc express incidence union and the edge expansion lower bound. -/
namespace SurvivingReleaseWindows
open Finset

variable {V E : Type} [DecidableEq V] [DecidableEq E]

def score (inc : Finset V → Finset E) (A : Finset E) (U : Finset V) : ℤ :=
  2 * ((A ∪ inc U).card : ℤ) - 9 * (U.card : ℤ)

def optimal (inc : Finset V → Finset E) (n : ℕ) (A : Finset E) (U : Finset V) : Prop :=
  U.card ≤ n ∧ ∀ W : Finset V, W.card ≤ n →
    score inc A U ≤ score inc A W ∧ (score inc A U = score inc A W → W ⊆ U)

structure Ports (V E : Type) [DecidableEq V] [DecidableEq E] (n : ℕ) where
  inc : Finset V → Finset E
  start : inc ∅ = ∅
  attach : ∀ U J, inc (U ∪ J) = inc U ∪ inc J
  expansion : ∀ U, U.card ≤ n → 47 * U.card ≤ 10 * (inc U).card

variable {n : ℕ} (P : Ports V E n) {A B : Finset E} {U W : Finset V}

theorem amount (win : optimal P.inc n A U) :
    U.card ≤ 5*A.card ∧ 2 * (A ∪ P.inc U).card ≤ 47 * A.card := by
  have a := (win.2 ∅ (by simp)).1
  simp only [score, P.start, union_empty, card_empty] at a
  have b := P.expansion U win.1
  have c : (P.inc U).card ≤ (A ∪ P.inc U).card :=
    card_le_card subset_union_right
  omega

theorem monoInc (sub : U ⊆ W) : P.inc U ⊆ P.inc W := by
  have e := P.attach U W
  rw [union_eq_right.mpr sub] at e
  exact e.symm ▸ (subset_union_left (s₁ := P.inc U) (s₂ := P.inc W))

theorem nested (win : optimal P.inc n A U) (other : optimal P.inc n B W)
    (sub : A ⊆ B) (room : 10*B.card ≤ n) : U ⊆ W := by
  have a := (amount P win).1
  have b := (amount P other).1
  have l := card_le_card sub
  have h := card_union_add_card_inter U W
  have union : (U ∪ W).card ≤ n := by omega
  have inter : (U ∩ W).card ≤ n :=
    le_trans (card_le_card inter_subset_left) win.1
  have t : A ∪ P.inc (U ∩ W) ⊆ (A ∪ P.inc U) ∩ (B ∪ P.inc W) := by
    apply subset_inter
    · exact union_subset_union (Subset.refl _) (monoInc P inter_subset_left)
    · exact union_subset_union sub (monoInc P inter_subset_right)
  have z : B ∪ P.inc (U ∪ W) = (A ∪ P.inc U) ∪ (B ∪ P.inc W) := by
    rw [P.attach]
    ext i
    simp only [mem_union]
    have : i ∈ A → i ∈ B := fun hi => sub hi
    tauto
  have aa := (win.2 _ inter).1
  have bb := (other.2 _ union).1
  have c := card_le_card t
  have d := card_union_add_card_inter (A ∪ P.inc U) (B ∪ P.inc W)
  have eq : score P.inc B W = score P.inc B (U ∪ W) := by
    unfold score at aa bb ⊢
    rw [z] at bb ⊢
    omega
  exact Subset.trans subset_union_left ((other.2 _ union).2 eq)

theorem fresh (win : optimal P.inc n A U) (J : Finset V)
    (apart : Disjoint U J) (pos : J.Nonempty) (room : U.card + J.card ≤ n) :
    9 * J.card < 2 * (P.inc J \ (A ∪ P.inc U)).card := by
  have q := card_union_of_disjoint apart
  have h := win.2 (U ∪ J) (by omega)
  obtain ⟨v,hv⟩ := pos
  have diff : score P.inc A U ≠ score P.inc A (U ∪ J) := by
    intro e
    exact disjoint_left.mp apart (h.2 e (mem_union_right _ hv)) hv
  have lt := lt_of_le_of_ne h.1 diff
  have b := card_sdiff_add_card_inter (P.inc J) (A ∪ P.inc U)
  have c := card_union_add_card_inter (P.inc J) (A ∪ P.inc U)
  unfold score at lt
  rw [P.attach, ← union_assoc, union_comm _ (P.inc J)] at lt
  omega

/-- For the smaller side J of a disconnected remainder, every new
incidence would use two ports, contradicting this strict inequality. -/
theorem outside (win : optimal P.inc n A U) (J : Finset V)
    (apart : Disjoint U J) (pos : J.Nonempty) (small : J.card ≤ n)
    (room : 125 * A.card ≤ n) :
    9 * J.card < 2 * (P.inc J \ (A ∪ P.inc U)).card := by
  by_contra! fail
  obtain ⟨a,b⟩ := amount P win
  have c := P.expansion J small
  have d := card_sdiff_add_card_inter (P.inc J) (A ∪ P.inc U)
  have e : (P.inc J ∩ (A ∪ P.inc U)).card ≤ (A ∪ P.inc U).card :=
    card_le_card inter_subset_right
  have bound : U.card + J.card ≤ n := by omega
  exact (not_lt_of_ge fail) (fresh P win J apart pos bound)

omit [DecidableEq V] in
theorem noPayment (T : Finset V) (p y : V → ℕ) (M : ℕ)
    (window : ∀ i ∈ T, p i ≤ y i ∧ y i ≤ 9)
    (total : M ∣ ∑ i ∈ T, y i) (size : 9 * T.card < M) :
    ∀ i ∈ T, p i = 0 := by
  have a := Finset.sum_le_sum (s := T) (fun i hi => (window i hi).2)
  rw [sum_const] at a
  change (∑ i ∈ T, y i) ≤ T.card * 9 at a
  have z : ∑ i ∈ T, y i = 0 := by
    by_contra h
    have t := Nat.le_of_dvd (Nat.pos_of_ne_zero h) total
    omega
  intro i hi
  have b := single_le_sum (f := y) (fun _ _ => Nat.zero_le _) hi
  have c := (window i hi).1
  omega

#print axioms amount
#print axioms nested
#print axioms fresh
#print axioms outside
#print axioms noPayment
end SurvivingReleaseWindows
