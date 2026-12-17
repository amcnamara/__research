import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr


/-!
A collapsed ball maps into one interval. Use all intervals even when
they overlap. The compensated radial potential can only decrease
on a covered increment. The last lemma prices a single
shell in the squared norm comparison.
-/

namespace PolarBalls
open Finset

noncomputable def used (a b t : ℝ) := max 0 (min b t - a)

theorem used_step {a b s t : ℝ} (h : s ≤ t) :
    used a b s ≤ used a b t := by
  unfold used
  gcongr

theorem covered_step {a b s t : ℝ} (h : s ≤ t) (ha : a ≤ s) (hb : t ≤ b) :
    used a b t - used a b s = t - s := by
  unfold used
  rw [min_eq_right hb, min_eq_right (h.trans hb),
      max_eq_right (sub_nonneg.mpr (ha.trans h)), max_eq_right (sub_nonneg.mpr ha)]
  ring

variable {ι : Type*}

theorem single_jump (S : Finset ι) (a b : ι → ℝ) (s t c : ℝ)
    (hc : 0 ≤ c) (hst : s ≤ t)
    (covered : t - s ≤ c ∨ ∃ i ∈ S, a i ≤ s ∧ t ≤ b i) :
    t - s ≤ c + ((∑ i ∈ S, used (a i) (b i) t) -
                 (∑ i ∈ S, used (a i) (b i) s)) := by
  rw [← sum_sub_distrib]
  have hp (i) (_ : i ∈ S) : 0 ≤ used (a i) (b i) t - used (a i) (b i) s :=
    sub_nonneg.mpr (used_step hst)
  rcases covered with hs | ⟨i, hi, ha, hb⟩
  · exact hs.trans (le_add_of_nonneg_right (sum_nonneg hp))
  · have hs := single_le_sum hp hi
    rw [covered_step hst ha hb] at hs
    exact hs.trans (le_add_of_nonneg_left hc)

theorem shell (S : Finset ι) (m e : ι → ℝ) (h r t : ℝ)
    (hp : 0 < h) (ht : 0 < t)
    (hm : ∀ i ∈ S, 0 ≤ m i)
    (he : ∀ i ∈ S, e i ≤ 4*r^2/(h^2*t))
    (mass : h*(∑ i ∈ S, m i) ≤ 128*r*t) :
    (∑ i ∈ S, m i * e i) ≤ 512*r^3/h^3 := by
  calc
    _ ≤ ∑ i ∈ S, m i * (4*r^2/(h^2*t)) :=
      sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (he _ hi) (hm _ hi))
    _ ≤ _ := by
      rw [← sum_mul]
      rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos (pow_pos hp 2) ht) (pow_pos hp 3)]
      nlinarith [mul_le_mul_of_nonneg_right mass (sq_nonneg (r*h))]

end PolarBalls

#print axioms PolarBalls.single_jump
#print axioms PolarBalls.shell
