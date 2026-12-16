import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Equiv.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-! An unverified guess of the XOR of two distinct words. The guess need
not even preserve the public clauses. We count the gap of the two outcomes. -/

namespace UnverifiedExchangeDirection
open scoped BigOperators Classical

variable {α : Type} [Fintype α]
abbrev F := ZMod 2
abbrev V (α : Type) := α → F

def dot (a b : V α) : F := ∑ j, a j * b j
def score (x : F) : ℤ := if x = 0 then 1 else -1
noncomputable def unitAt (j : α) (v : F) (i : α) : F := if i = j then v else 0

noncomputable def choose (a u : V α) (j : α) : V α :=
  a + unitAt j (1 + dot a u)

theorem left (a b x : V α) : dot (a+b) x = dot a x + dot b x := by
  simp [dot, add_mul, Finset.sum_add_distrib]

theorem right (a x y : V α) : dot a (x+y) = dot a x + dot a y := by
  simp [dot, mul_add, Finset.sum_add_distrib]

theorem mono (j : α) (v : F) (x : V α) : dot (unitAt j v) x = v * x j := by
  simp [dot, unitAt, ite_mul]

theorem notzero (x : F) (h : x ≠ 0) : x = 1 := by
  exact (show ∀ y : F, y ≠ 0 → y = 1 by decide) x h

theorem balanced (x : V α) (h : x ≠ 0) (c : F) :
    (∑ a : V α, score (dot a x + c)) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! bad
    exact h (funext bad)
  have neg (a : V α) :
      score (dot (a+unitAt i 1) x + c) = -score (dot a x + c) := by
    rw [left, mono, notzero _ hi, one_mul, add_right_comm]
    exact (show ∀ y : F, score (y+1) = -score y by decide) _
  have eq := Equiv.sum_comp (Equiv.addRight (unitAt i 1)) (fun a => score (dot a x + c))
  simp only [Equiv.coe_addRight, neg, Finset.sum_neg_distrib] at eq
  linarith

theorem conditioned (d u : V α) (hd : d ≠ 0) (j : α) (hj : u j = 1) :
    (∑ a : V α, score (dot (choose a u j) d)) =
      if d = u then -(Fintype.card (V α) : ℤ) else 0 := by
  simp only [choose,left,mono]
  by_cases h : d = u
  · have same (z : F) : z + (1+z)*1 = 1 := by
      exact (show ∀ v : F, v + (1+v)*1 = 1 by decide) z
    have s : score 1 = -1 := by decide
    rw [if_pos h]
    simp only [h, hj, same, s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp
  · rw [if_neg h]
    by_cases zero : d j = 0
    · simpa [zero] using balanced d hd 0
    · have hnu : d+u ≠ 0 := by
        intro hu
        apply h
        funext i
        have small : ∀ v w : F, v+w=0 → v=w := by decide
        exact small _ _ (congrFun hu i)
      rw [notzero _ zero]
      have sw (a : V α) : dot a d + (1+dot a u)*1 = dot a (d+u) + 1 := by
        rw [right,mul_one,add_comm 1,add_assoc]
      simp only [sw]
      exact balanced (d+u) hnu 1

variable {β : Type} [Fintype β]

/-- Draw i and the mask independently. An omitted entry asks for an
unconditioned parity, as required for dyadic padding. -/
theorem list (x y : V α) (hne : x ≠ y) (u : β → V α) (j : β → α)
    (ok : ∀ i, u i ≠ 0 → u i (j i) = 1) :
    let ask := fun i a => if u i = 0 then a else choose a (u i) (j i)
    (∑ i, ∑ a, score (dot (ask i a) x + dot (ask i a) y)) =
      -(((Finset.univ.filter (fun i => u i = x+y)).card : ℤ) *
        (Fintype.card (V α) : ℤ)) := by
  have nd : x+y ≠ 0 := by
    intro E
    apply hne
    funext i
    have small : ∀ v w : F, v+w=0 → v=w := by decide
    exact small _ _ (congrFun E i)
  dsimp only
  simp only [← right]
  have aux (i : β) :
      (∑ a, score (dot (if u i = 0 then a else choose a (u i) (j i)) (x+y))) =
        if u i = x+y then -(Fintype.card (V α) : ℤ) else 0 := by
    by_cases h : u i = 0
    · simpa [h,Ne.symm nd] using balanced (x+y) nd 0
    · simpa [h,eq_comm] using conditioned (x+y) (u i) nd (j i) (ok i h)
  simp only [aux,← Finset.sum_filter, Finset.sum_const, Finset.card_univ,
             nsmul_eq_mul,mul_neg]

#print axioms balanced
#print axioms conditioned
#print axioms list
end UnverifiedExchangeDirection
