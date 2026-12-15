import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open scoped RealInnerProductSpace
open Finset

/-!
At thirteen labels the four-message equality bound loses a positive
amount. This proof starts at the projectors for two different replies,
after uniformizing labels and message names. All spaces are realified.
Only operators of different parties have to commute for each reply.
-/

namespace TwoRepliesAtThirteen

abbrev Label := Fin 13
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Projector (A : E →ₗ[ℝ] E) : Prop where
  idem : ∀ x, A (A x) = A x
  symm : ∀ x y, ⟪A x, y⟫ = ⟪x, A y⟫

theorem Projector.pair {A : E →ₗ[ℝ] E} (h : Projector A) (v : E) :
    ⟪v, A v⟫ = ‖A v‖ ^ 2 := by
  simpa only [h.idem, real_inner_self_eq_norm_sq] using (h.symm v (A v)).symm

theorem Projector.residual {A : E →ₗ[ℝ] E} (h : Projector A) (v : E) :
    ‖v - A v‖ ^ 2 = ‖v‖ ^ 2 - ‖A v‖ ^ 2 := by
  rw [norm_sub_sq_real, h.pair]
  ring

variable {w : E} {r : ℝ}

/-- For one fixed message the Alice and Bob effects are P and B.
We require perfect zeros off the diagonal. Matching indices give
joint probability r, and Alice sends this message with chance 1/4. -/
structure Reply (w : E) (r : ℝ) where
  P : Label → E →ₗ[ℝ] E
  B : Label → E →ₗ[ℝ] E
  alice : ∀ i, Projector (P i)
  bob : ∀ i, Projector (B i)
  commute : ∀ i j v, P i (B j v) = B j (P i v)
  wrong : ∀ i j, i ≠ j → P i (B j w) = 0
  prob : ∀ i, ‖P i w‖ ^ 2 = 1 / 4
  joint : ∀ i, ‖P i (B i w)‖ ^ 2 = r

namespace Reply
variable (R : Reply w r)

def hit (i : Label) : E := R.P i (R.B i w)
def unused (i : Label) : E := R.P i w - R.hit i
def common : E := w - ∑ i, R.hit i

theorem hit_sq (i : Label) : ‖R.hit i‖ ^ 2 = r := R.joint i

theorem hit_inner (i : Label) : ⟪R.hit i, w⟫ = r := by
  refine Eq.trans ?_ (R.hit_sq i)
  rw [← real_inner_self_eq_norm_sq]
  unfold hit
  rw [(R.alice i).symm, (R.alice i).symm, (R.alice i).idem, R.commute i i,
    (R.bob i).symm, (R.bob i).symm, (R.bob i).idem]

theorem unused_sq (i : Label) : ‖R.unused i‖ ^ 2 = 1 / 4 - r := by
  unfold unused hit
  rw [R.commute, (R.bob i).residual, R.prob, ← R.commute, R.joint]

theorem hit_residual (v : E) (i : Label) (h : R.B i v = R.B i w) :
    ‖v - R.hit i‖ ^ 2 = ‖v‖ ^ 2 - r := by
  have e : ⟪v, R.hit i⟫ = ‖R.hit i‖ ^ 2 := by
    unfold hit
    rw [← real_inner_self_eq_norm_sq, ← (R.alice i).symm v (R.B i w)]
    rw [← (R.bob i).symm, ← R.commute, h]
    exact (R.hit_inner i).trans <| (R.hit_sq i).symm.trans
      (real_inner_self_eq_norm_sq (R.hit i)).symm
  rw [norm_sub_sq_real, e, R.hit_sq]
  ring

theorem next_test (i j : Label) (hij : i ≠ j) (v : E) (h : R.B j v = R.B j w) :
    R.B j (v - R.P i v) = R.B j w := by
  rw [map_sub, ← R.commute, h, R.wrong i j hij, sub_zero]

/-- Subtract the tests one by one. At every step the removed component
contains the same hit vector as on the original state. The extra squared
norms telescope. Use a linear scale z for Cauchy's inequality. -/
theorem chain (z : ℝ) (hz : 0 ≤ z) (s : Finset Label) (hs : s.Nonempty)
    (v : E) (h : ∀ j ∈ s, R.B j v = R.B j w) :
    2 * z * ‖v - ∑ j ∈ s, R.hit j‖ ≤
      (s.card : ℝ) * (z ^ 2 - r) + ‖v‖ ^ 2 := by
  induction s using Finset.induction_on generalizing v with
  | empty => simp at hs
  | @insert i s hi ih =>
    have ei := h i (mem_insert_self i s)
    rw [card_insert_of_not_mem hi, Nat.cast_add, Nat.cast_one, sum_insert hi]
    by_cases he : s = ∅
    · subst s
      rw [sum_empty, add_zero, card_empty, Nat.cast_zero]
      linarith only [R.hit_residual v i ei, sq_nonneg (‖v - R.hit i‖ - z)]
    have hr := ih (nonempty_iff_ne_empty.mpr he) (v - R.P i v) (by
      intro j hj
      exact R.next_test i j (by rintro rfl; exact hi hj) v (h j (mem_insert_of_mem hj)))
    have hp : ‖R.P i v - R.hit i‖ ^ 2 = ‖R.P i v‖ ^ 2 - r := by
      have ee : R.B i (R.P i v) = R.hit i := by rw [← R.commute, ei]; rfl
      simpa only [ee, R.hit_sq] using (R.bob i).residual (R.P i v)
    have hb : ‖v - (R.hit i + ∑ j ∈ s, R.hit j)‖ ≤
        ‖R.P i v - R.hit i‖ + ‖v - R.P i v - ∑ j ∈ s, R.hit j‖ := by
      convert norm_add_le (R.P i v - R.hit i) (v - R.P i v - ∑ j ∈ s, R.hit j) using 2
      abel
    have hz' : 0 ≤ 2*z := by linarith
    linarith only [hr, hp, (R.alice i).residual v, sq_nonneg (‖R.P i v - R.hit i‖ - z),
      mul_le_mul_of_nonneg_left hb hz']

theorem twelve (i : Label) : (univ.erase i).card = 12 := by
  rw [card_erase_of_mem (mem_univ i)]
  decide

/-- The standard one-sided estimate allows joint probability 1/16.
If the joint probability is even close to it, the unused components
of all thirteen tests are close to the same vector. -/
theorem first (hw : ‖w‖ ^ 2 = 1) (i : Label) (z : ℝ) (hz : 0 ≤ z) :
    2 * z * ‖R.common - R.unused i‖ ≤ 12 * (z ^ 2 - r) + 3 / 4 := by
  have hs : (univ.erase i).Nonempty := card_pos.mp (by rw [twelve]; decide)
  have h := R.chain z hz (univ.erase i) hs (w - R.P i w) (by
    intro j hj
    exact R.next_test i j (mem_erase.mp hj).1.symm w rfl)
  rw [twelve, (R.alice i).residual, hw, R.prob] at h
  unfold common unused
  rw [← sum_erase_add univ R.hit (mem_univ i),
    show w - ((∑ j ∈ univ.erase i, R.hit j) + R.hit i) - (R.P i w - R.hit i) =
       w - R.P i w - ∑ j ∈ univ.erase i, R.hit j by abel]
  push_cast at h
  linarith only [h]

theorem close (hw : ‖w‖ ^ 2 = 1) (hr : 1 / 16 - 1 / 82944 ≤ r) (i : Label) :
    ‖R.common - R.unused i‖ ≤ 1 / 24 := by
  linarith only [R.first hw i (1 / 288) (by norm_num), hr]

theorem mass (hw : ‖w‖ ^ 2 = 1) : ⟪R.common, w⟫ = 1 - 13 * r := by
  have hc : (univ : Finset Label).card = 13 := by decide
  unfold common
  simp only [inner_sub_left, real_inner_self_eq_norm_sq, hw, sum_inner, hit_inner,
    sum_const, hc, nsmul_eq_mul]
  norm_num

theorem common_norm (hw : ‖w‖ ^ 2 = 1) (hr : 1 / 16 - 1 / 82944 ≤ r) :
    ‖R.common‖ ≤ 1 / 24 + 1 / 2 := by
  have hu : ‖R.unused 0‖ ≤ 1 / 2 := by
    nlinarith only [R.unused_sq 0, hr]
  have hb := norm_add_le (R.common - R.unused 0) (R.unused 0)
  rw [sub_add_cancel] at hb
  exact hb.trans (add_le_add (R.close hw hr 0) hu)

include R in
theorem cap (hw : ‖w‖ ^ 2 = 1) : r ≤ 1 / 16 := by
  linarith only [R.first hw 0 0 le_rfl]

end Reply

variable (A C : Reply w r)

/-- A component from the first reply nearly perpendicular to every
test in the other reply has small pairing with each test vector. -/
theorem cross (hw : ‖w‖ ^ 2 = 1) (hr : 1 / 16 - 1 / 82944 ≤ r)
    (exclusive : ∀ i x, C.P i (A.P i x) = 0)
    (i : Label) (y : E) (hy : C.P i y = y) :
    ⟪A.common, y⟫ ≤ (1 / 24) * ‖y‖ := by
  have hu : ⟪A.unused i, y⟫ = 0 := by
    have hz : C.P i (A.unused i) = 0 := by
      unfold Reply.unused Reply.hit
      rw [map_sub, exclusive, exclusive, sub_zero]
    rw [← hy, ← (C.alice i).symm, hz, inner_zero_left]
  have hb := (le_abs_self _).trans (abs_real_inner_le_norm (A.common - A.unused i) y)
  rw [inner_sub_left, hu, sub_zero] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (A.close hw hr i) (norm_nonneg _))

/-- Quantitative exclusion at two replies. No commutation is assumed
between Alice's measurements for different labels. -/
theorem two_replies (hw : ‖w‖ ^ 2 = 1)
    (exclusive : ∀ i x, C.P i (A.P i x) = 0) :
    r < 1 / 16 - 1 / 82944 := by
  by_contra! hr
  have h₁ (i : Label) : ⟪A.common, C.hit i⟫ ≤ 1 / 96 := by
    have hi := cross A C hw hr exclusive i (C.hit i) ((C.alice i).idem _)
    have ht : ‖C.hit i‖ ≤ 1 / 4 := by nlinarith only [C.hit_sq i, C.cap hw]
    linarith only [ht, hi]
  have h₂ : ⟪A.common, C.unused 0⟫ ≤ 1 / 48 := by
    have e : C.P 0 (C.unused 0) = C.unused 0 := by
      unfold Reply.unused Reply.hit
      rw [map_sub, (C.alice 0).idem, (C.alice 0).idem]
    have hu : ‖C.unused 0‖ ≤ 1 / 2 := by nlinarith only [C.unused_sq 0, hr]
    linarith only [cross A C hw hr exclusive 0 (C.unused 0) e, hu]
  have h₃ : ⟪A.common, C.common - C.unused 0⟫ ≤ (1 / 24 + 1 / 2) * (1 / 24) :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul (A.common_norm hw hr) (C.close hw hr 0)
        (norm_nonneg _) (by norm_num)))
  have hs := sum_le_card_nsmul univ (fun i => ⟪A.common, C.hit i⟫) (1 / 96)
    (fun i _ => h₁ i)
  have hc : (univ : Finset Label).card = 13 := by decide
  rw [hc, nsmul_eq_mul] at hs
  push_cast at hs
  have he : C.common = w - ∑ i, C.hit i := rfl
  rw [inner_sub_right, he, inner_sub_right, inner_sum, A.mass hw] at h₃
  linarith only [A.cap hw, h₂, h₃, hs]

#print axioms Reply.chain
#print axioms Reply.first
#print axioms two_replies

end TwoRepliesAtThirteen
