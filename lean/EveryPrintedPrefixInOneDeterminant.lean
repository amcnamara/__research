import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-! Within an ordered letter, both positions around each selected
indicator copy are actual raw prefixes. Recover an arbitrary letter
function times the incoming sign as a linear combination. -/

namespace EveryPrintedPrefixInOneDeterminant
open Finset

variable {L : Type} [Fintype L] [DecidableEq L]

def after (p : ℚ) (a x : L) := p * (1-2 * (if a=x then 1 else 0))

theorem factor (s : ℚ) (x : L) (f : L → ℚ)
    (p : L → L → ℚ) (unit : ∀ a, p a a * p a a = 1) :
    (∑ a, f a * p a a / 2 *
      (s * p a x - s * after (p a x) a x)) = s * f x := by
  rw [sum_eq_single x]
  · rw [after, if_pos rfl]
    calc
      _ = s * f x * (p x x * p x x) := by ring
      _ = s * f x := by rw [unit,mul_one]
  · intro a _ ne
    simp [after,ne]
  · simp

omit [DecidableEq L] in
/-- A fresh balanced site makes the whole sign average zero even
if every other coordinate is kept. -/
theorem erased {X : Type} [Fintype X]
    (f : L → ℚ) (g : X → ℚ) (zero : ∑ a, f a = 0) :
    (∑ x, ∑ a, g x * f a) = 0 := by simp [← mul_sum,zero]

/-- Crossing a letter by two paths from the same chain removes
the earlier incoming sign. -/
theorem between (u v f g : ℚ) (hu : u*u=1) :
    (u*f)*(u*v*g) = f*v*g := by
  calc
    _ = (u*u)*(f*v*g) := by ring
    _ = _ := by rw [hu,one_mul]

/-- Fresh letters relative to one widely separated interval. -/
theorem clean {t v c : ℕ} (pos : 0 < t) (expansion : 39*t < 20*v)
    (forest : t < 8 → v = 2*t+1) (far : 2 ≤ c → 50*c ≤ t) :
    7*t < 4*(v-c) := by
  by_cases m : 2 ≤ c
  · have := far m; omega
  by_cases s : t < 8
  · have := forest s; omega
  omega

/-- Swapping a bad position into a slot outside both forbidden lists. -/
theorem slot {I : Type} [Fintype I] [DecidableEq I]
    (nearBad conflict : Finset I)
    (small : nearBad.card + conflict.card < Fintype.card I) :
    ∃ j, j ∉ nearBad ∧ j ∉ conflict := by
  by_contra! h
  have cover : (univ : Finset I) ⊆ nearBad ∪ conflict := by
    intro i _
    by_cases e : i ∈ nearBad
    · exact mem_union_left _ e
    exact mem_union_right _ (h i e)
  have b := card_le_card cover
  rw [card_univ] at b
  exact (not_lt.mpr (b.trans (card_union_le _ _))) small

#print axioms factor
#print axioms erased
#print axioms between
#print axioms clean
#print axioms slot
end EveryPrintedPrefixInOneDeterminant
