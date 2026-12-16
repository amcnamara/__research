import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The uniform local laws on subsets of public tables carry a weighted
Laplacian, killed nowhere. Its inverse on mean-zero vectors must be
bounded in the supremum norm, not just in the weighted Euclidean norm.
-/
namespace UniformTableLayer

open Finset

variable {X : Type*} [Fintype X]

noncomputable def lap (p : X → X → ℝ) (g : X → ℝ) (x : X) : ℝ :=
  ∑ y, p x y * (g x - g y)

theorem strictRoot (p : X → X → ℝ) (pos : ∀ x y, 0 ≤ p x y)
    (o : X) (f : X → ℝ) (neg : ∀ x, x ≠ o → lap p f x < 0) (z : X) :
    f z ≤ f o := by
  obtain ⟨x, _, m⟩ := exists_max_image univ f ⟨z, mem_univ z⟩
  have h : 0 ≤ lap p f x :=
    sum_nonneg fun y hy => mul_nonneg (pos x y) (sub_nonneg.mpr (m y hy))
  have hx : x = o := by
    by_contra hx
    exact (not_lt_of_ge h) (neg x hx)
  exact hx ▸ m z (mem_univ z)

theorem below (p : X → X → ℝ) (pos : ∀ x y, 0 ≤ p x y)
    (o : X) (f h : X → ℝ) (h0 : h o = 0)
    (drift : ∀ x, x ≠ o → 1 ≤ lap p h x)
    (C : ℝ) (cp : 0 ≤ C) (res : ∀ x, x ≠ o → lap p f x ≤ C) (z : X) :
    f z - f o ≤ C * h z := by
  have bump : ∀ a : ℝ, C < a → f z - f o ≤ a * h z := by
    intro a ha
    have hn : ∀ x, x ≠ o → lap p (fun i => f i - a * h i) x < 0 := by
      intro x hx
      have formula : lap p (fun i => f i - a * h i) x =
          lap p f x - a * lap p h x := by
        unfold lap
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [formula]
      nlinarith [drift x hx, res x hx]
    have s := strictRoot p pos o _ hn z
    rw [h0, mul_zero] at s
    linarith
  by_contra! n
  by_cases hh : h z ≤ 0
  · linarith [bump (C+1) (by linarith), show (C+1)*h z = C*h z+h z by ring]
  have hp := lt_of_not_ge hh
  obtain ⟨a, ha, hb⟩ := exists_between ((lt_div_iff₀ hp).mpr n)
  exact (not_lt.mpr (bump a ha)) ((lt_div_iff₀ hp).mp hb)

theorem centeredInverse (p : X → X → ℝ) (pos : ∀ x y, 0 ≤ p x y)
    (o : X) (f h : X → ℝ) (h0 : h o = 0)
    (drift : ∀ x, x ≠ o → 1 ≤ lap p h x)
    (C L : ℝ) (cp : 0 ≤ C) (range : ∀ x, h x ≤ L)
    (res : ∀ x, x ≠ o → |lap p f x| ≤ C)
    (μ : X → ℝ) (nonneg : ∀ i, 0 ≤ μ i) (sumone : ∑ x, μ x = 1)
    (center : ∑ x, μ x * f x = 0) (z : X) :
    |f z| ≤ 2*L*C := by
  have one : ∀ x, f x - f o ≤ C*L := fun x =>
    (below p pos o f h h0 drift C cp (fun i hi =>
      (abs_le.mp (res i hi)).2) x).trans (mul_le_mul_of_nonneg_left (range x) cp)
  have two : ∀ x, f o - f x ≤ C*L := by
    intro x
    have m : ∀ i, i ≠ o → lap p (fun z => -f z) i ≤ C := by
      intro i hi
      have e : lap p (fun z => -f z) i = -lap p f i := by
        unfold lap
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [e]
      linarith [(abs_le.mp (res i hi)).1]
    linarith [below p pos o _ h h0 drift C cp m x,
      mul_le_mul_of_nonneg_left (range x) cp]
  have upper := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (two i) (nonneg i))
  have lower := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (one i) (nonneg i))
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, center, sumone] at upper lower
  rw [abs_le]
  constructor <;> linarith [one z, two z]

theorem tail (E : ℕ → ℝ) (b a : ℝ) (ha : 0 ≤ a) :
    ∀ n, E n ≤ b → (∀ i < n, E i ≤ E (i+1)/2 + a) →
      E 0 ≤ (1/2 : ℝ)^n * b + 2*a := by
  intro n
  induction n generalizing E with
  | zero =>
    intro h _
    rw [pow_zero]
    linarith
  | succ n ih =>
    intro h step
    have s := ih (fun i => E (i+1)) h (fun i hi => step (i+1) (Nat.succ_lt_succ hi))
    rw [pow_succ]
    linarith [step 0 (Nat.zero_lt_succ n)]

#print axioms UniformTableLayer.centeredInverse
#print axioms UniformTableLayer.tail

end UniformTableLayer
