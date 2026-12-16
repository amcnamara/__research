import Mathlib.Data.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A collection of normalized section densities missing a common
error set has a member with excess expected pair intersection. This
uses the actual conditional law of the witnesses, not a uniform
distribution on the distinct sections. -/
namespace SectionOverlap
open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] [Fintype Y]

noncomputable def mix (w : Y → ℝ) (f : Y → X → ℝ) (x : X) : ℝ :=
  ∑ y, w y * f y x

theorem normalized (μ : X → ℝ) (w : Y → ℝ) (f : Y → X → ℝ)
    (hw : ∑ y, w y = 1) (hf : ∀ y, ∑ x, μ x * f y x = 1) :
    ∑ x, μ x * mix w f x = 1 := by
  unfold mix
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ y, w y * ∑ x, μ x * f y x := by
      simp only [mul_sum]
      exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring
    _ = 1 := by simp [hf,hw]

theorem moment (μ : X → ℝ) (w : Y → ℝ) (f : Y → X → ℝ) :
    ∑ x, μ x * (mix w f x)^2 =
      ∑ i, w i * ∑ j, w j * ∑ x, μ x * (f i x * f j x) := by
  unfold mix
  simp only [pow_two, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring

theorem reference (μ : X → ℝ) (w : Y → ℝ) (f : Y → X → ℝ)
    (hμ : ∑ x, μ x = 1) (hw : ∑ y, w y = 1)
    (nx : ∀ x, 0 ≤ μ x) (ny : ∀ y, 0 ≤ w y)
    (hf : ∀ y, ∑ x, μ x * f y x = 1)
    (E : Finset X) (miss : ∀ x ∈ E, ∀ y, f y x = 0) :
    ∃ i, 1 + ∑ x ∈ E, μ x ≤ ∑ j, w j * ∑ x, μ x * (f i x * f j x) := by
  have v : ∑ x ∈ E, μ x ≤ ∑ x, μ x * (mix w f x - 1)^2 := by
    calc
      _ = ∑ x ∈ E, μ x * (mix w f x - 1)^2 := by
        exact sum_congr rfl fun x hx => by simp [mix,miss x hx]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => mul_nonneg (nx x) (sq_nonneg _))
  have hi : 1 + ∑ x ∈ E, μ x ≤ ∑ x, μ x * (mix w f x)^2 := by
    have eq : ∑ x, μ x * (mix w f x - 1)^2 =
        (∑ x, μ x * (mix w f x)^2) - 2 * (∑ x, μ x * mix w f x) + ∑ x, μ x := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun x _ => by ring
    rw [eq,hμ, normalized μ w f hw hf] at v
    linarith
  rw [moment] at hi
  have ne : (univ : Finset Y).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hw
    linarith
  obtain ⟨i,_,h⟩ := exists_max_image univ
    (fun i => ∑ j, w j * ∑ x, μ x * (f i x * f j x)) ne
  refine ⟨i, hi.trans ?_⟩
  calc
    _ ≤ ∑ j, w j * ∑ k, w k * ∑ x, μ x * (f i x * f k x) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (h j hj) (ny j)
    _ = _ := by rw [← sum_mul,hw,one_mul]

/-- Group the reference intersections. A zero excess is allowed in
the score bound at level zero. Positive levels cost their overlap. -/
theorem level (w : Y → ℝ) (score cap : Y → ℝ)
    (hw : ∑ y, w y = 1) (nw : ∀ y, 0 ≤ w y)
    (r : ℕ) (t : Y → ℕ) (ht : ∀ y, t y ≤ r)
    (top : ∀ y, score y ≤ cap y)
    (cost : ∀ y, cap y = (2:ℝ) ^ t y)
    (δ : ℝ) (hδ : 0 < δ) (excess : 1 + δ ≤ ∑ y, w y * score y) :
    ∃ j ∈ Icc 1 r, δ ≤ r * ((2:ℝ)^j * ∑ y ∈ univ.filter (fun y => t y = j), w y) := by
  let pay (j : ℕ) := (2:ℝ)^j * ∑ y ∈ univ.filter (fun y => t y = j), w y
  have total : δ ≤ ∑ j ∈ Icc 1 r, pay j := by
    have hh : ∑ y, w y * score y ≤ ∑ y, (w y + ∑ j ∈ Icc 1 r,
        if t y = j then (2:ℝ)^j * w y else 0) := by
      refine sum_le_sum fun y _ => ?_
      have base := mul_le_mul_of_nonneg_left (top y) (nw y)
      rw [cost] at base
      by_cases z : t y = 0
      · simpa [z] using base
      · have mem : t y ∈ Icc 1 r := mem_Icc.mpr ⟨Nat.pos_of_ne_zero z,ht y⟩
        rw [sum_ite_eq, if_pos mem]
        linarith [nw y]
    rw [sum_add_distrib,hw,sum_comm] at hh
    have step : δ ≤ ∑ j ∈ Icc 1 r, ∑ y, if t y = j then (2:ℝ)^j * w y else 0 :=
      by linarith
    simpa only [pay,mul_sum,sum_filter,mul_ite,mul_zero] using step
  have ne : (Icc 1 r).Nonempty := by
    apply Classical.byContradiction
    intro h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at total
    linarith
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ pay ne
  refine ⟨j,hj,total.trans ?_⟩
  calc
    _ ≤ ∑ _k ∈ Icc 1 r, pay j := sum_le_sum hmax
    _ = _ := by simp [pay,Nat.card_Icc]

end SectionOverlap

#print axioms SectionOverlap.reference
#print axioms SectionOverlap.level
