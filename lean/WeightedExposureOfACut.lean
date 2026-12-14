import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/- Every chosen cut has to work for all answers. One injection must work
   for every factor, even though their subsequent cuts can differ. -/
namespace WeightedExposureOfACut
open Finset

structure Tree (S T A : Type) where
  cap : S → Bool
  cuts : S → Finset T
  answers : S → T → Finset A
  next : S → T → A → S
  weight : S → T → ℝ
  pos : ∀ s t, 0 ≤ weight s t

variable {S T A I F : Type} (g : Tree S T A)

def accepts : ℕ → S → Prop
  | 0, _ => False
  | n+1, s => g.cap s = false ∧
      ((∑ t ∈ g.cuts s, g.weight s t) ≤ 1 ∨
       ∃ t ∈ g.cuts s, 0 < g.weight s t ∧
       ∀ a ∈ g.answers s t, accepts n (g.next s t a))

def cost : ℕ → S → ℝ
  | 0, _ => 1
  | n+1, s => if g.cap s then 1 else
     ∑ t ∈ g.cuts s, g.weight s t *
       ∑ a ∈ g.answers s t, cost n (g.next s t a)

theorem nonneg (n : ℕ) (s : S) : 0 ≤ cost g n s := by
  induction n generalizing s with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [cost]
    split
    · exact zero_le_one
    · exact sum_nonneg (fun t _ => mul_nonneg (g.pos s t)
        (sum_nonneg (fun a _ => ih (g.next s t a))))

theorem choose (n : ℕ) (s : S) (small : cost g n s < 1) : accepts g n s := by
  induction n generalizing s with
  | zero => exact (lt_irrefl _ small).elim
  | succ n ih =>
    rw [cost] at small
    cases h : g.cap s with
    | true => simp [h] at small
    | false =>
      simp only [h, Bool.false_eq_true, ↓reduceIte] at small
      rw [accepts]
      refine ⟨h, ?_⟩
      by_cases stop : (∑ t ∈ g.cuts s, g.weight s t) ≤ 1
      · exact Or.inl stop
      right
      by_contra nope
      have lower : (∑ t ∈ g.cuts s, g.weight s t) ≤
          ∑ t ∈ g.cuts s, g.weight s t *
            ∑ a ∈ g.answers s t, cost g n (g.next s t a) := by
        apply sum_le_sum
        intro t ht
        rcases (g.pos s t).eq_or_lt with z | p
        · rw [← z, zero_mul]
        have fails : ¬ ∀ a ∈ g.answers s t, cost g n (g.next s t a) < 1 := by
          intro good
          exact nope ⟨t, ht, p, fun a ha => ih _ (good a ha)⟩
        obtain ⟨a, bad⟩ := not_forall.mp fails
        obtain ⟨ha, big⟩ := not_forall.mp bad
        have one := (not_lt.mp big).trans (single_le_sum
          (f := fun a => cost g n (g.next s t a))
          (fun a _ => nonneg g n (g.next s t a)) ha)
        exact le_mul_of_one_le_right p.le one
      exact stop (lower.trans small.le)

theorem common (n : ℕ) (roots : I → F → S) (draws : Finset I) (factors : Finset F)
    (budget : (∑ i ∈ draws, ∑ f ∈ factors, cost g n (roots i f)) < (draws.card : ℝ)) :
    ∃ i ∈ draws, ∀ f ∈ factors, accepts g n (roots i f) := by
  by_contra none
  apply (not_le.mpr budget)
  have point : ∀ i ∈ draws, (1 : ℝ) ≤ ∑ f ∈ factors, cost g n (roots i f) := by
    intro i hi
    by_contra! small
    refine none ⟨i, hi, ?_⟩
    exact fun f hf => choose g n _ (lt_of_le_of_lt
      (single_le_sum (f := fun f => cost g n (roots i f))
        (fun f _ => nonneg g n (roots i f)) hf) small)
  simpa using sum_le_sum point

#print axioms choose
#print axioms common
end WeightedExposureOfACut
