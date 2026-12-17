import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The basic accounting for a store chosen before the measurement.
Drawing one actual old word weights the surviving cells by size. -/
namespace ProposalMass
open Finset

variable {A B Ω : Type*} [Fintype A] [Fintype B] [Fintype Ω]
    [DecidableEq B]

def load (h : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a, if h a = b then p a else 0

theorem collision (h : A → B) (p : A → ℝ) :
    ∑ b, load h p b ^ 2 =
    ∑ a, ∑ c, if h a = h c then p a * p c else 0 := by
  simp only [load, pow_two, sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_eq_single (h a)]
  · simp [eq_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem paired (h : Ω → A → B) (q p : A → ℝ) [DecidableEq A] (r : ℝ)
    (pair : ∀ a c, ∑ i, (if h i a = h i c then (1 : ℝ) else 0)
                  = Fintype.card Ω * (if a = c then (1 : ℝ) else r)) :
    ∑ i, ∑ b, load (h i) p b * load (h i) q b =
      (Fintype.card Ω : ℝ) *
        (r * (∑ a, p a) * (∑ a, q a) + (1-r) * ∑ a, p a * q a) := by
  have eq (i : Ω) :
      ∑ b, load (h i) p b * load (h i) q b =
       ∑ a, ∑ c, (if h i a = h i c then (1 : ℝ) else 0) * (p a * q c) := by
    simp only [load, sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    rw [sum_eq_single (h i a)]
    · simp [eq_comm]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [eq]
  rw [sum_comm]
  have per (a : A) :
      (∑ i, ∑ c, (if h i a = h i c then (1 : ℝ) else 0) * (p a * q c)) =
      Fintype.card Ω * (r * p a * ∑ c, q c + (1-r) * p a * q a) := by
    rw [sum_comm]
    simp_rw [← sum_mul, pair]
    have e : (1-r) * p a * q a = ∑ c, if a = c then (1-r) * p a * q c else 0 := by simp
    rw [e]
    simp only [mem_univ, if_true, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro c _
    by_cases hx : a = c
    · subst c; simp only [if_true]; ring
    · simp only [if_neg hx]; ring
  simp_rw [per]
  rw [← mul_sum]
  congr 1
  simp only [sum_add_distrib, sum_mul, mul_sum]
  congr 1
  · rw [sum_comm]
  · apply sum_congr rfl; intro a _; ring

omit [DecidableEq B] in
theorem meanPrice (f : B → ℝ) (hf : ∀ b, 0 ≤ f b) (c : ℝ) :
    (∑ b, f b * (c / f b)) =
       ((univ.filter fun b => 0 < f b).card : ℝ) * c := by
  rw [← nsmul_eq_mul, ← sum_const]
  rw [sum_filter]
  apply sum_congr rfl
  intro b _
  by_cases pos : 0 < f b
  · rw [if_pos pos, mul_div_cancel₀ _ pos.ne']
  · simp [not_lt.mp pos |>.antisymm (hf b)]

#print axioms collision
#print axioms paired
#print axioms meanPrice
end ProposalMass
