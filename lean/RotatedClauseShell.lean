import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

/-! The common part of a row ball fixes each local pass map, with a
different interior for each tested row set. All vectors are realified. -/

open Finset
open scoped RealInnerProductSpace

namespace RotatedClauseShell
noncomputable section

variable {I X E : Type} [DecidableEq I] [Fintype I] [Fintype X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def inside (S : Finset I) (r : ℕ) : Finset (Finset I) :=
  univ.filter fun Y => (Y ∪ S).card ≤ r

def band (S : Finset I) (r : ℕ) : Finset (Finset I) :=
  (inside ∅ r) \ inside S r

theorem band_width (S : Finset I) (r : ℕ) {Y : Finset I} (h : Y ∈ band S r) :
    Y.card ≤ r ∧ r < Y.card + S.card := by
  simp only [band, inside, mem_sdiff, mem_filter, mem_univ, true_and, union_empty,
    not_le] at h
  exact ⟨h.1, lt_of_lt_of_le h.2 (card_union_le Y S)⟩

def toggle (i : I) (Y : Finset I) := if i ∈ Y then Y.erase i else insert i Y

omit [Fintype I] in
lemma toggle_twice (i : I) (Y : Finset I) : toggle i (toggle i Y) = Y := by
  by_cases h : i ∈ Y
  · simp [toggle, h, insert_erase h]
  · simp [toggle, h]

omit [Fintype I] in
lemma stays {S : Finset I} {i : I} (hi : i ∈ S) (Y : Finset I) :
    toggle i Y ∪ S = Y ∪ S := by
  ext j
  by_cases hj : j = i
  · subst j
    simp [hi]
  · by_cases h : i ∈ Y <;> simp [toggle, h, hj]

theorem cancels (c : I → ℝ) (S : Finset I) (r : ℕ)
    (bad : ∃ i ∈ S, c i = -1) :
    ∑ Y ∈ inside S r, ∏ i ∈ Y, c i = 0 := by
  obtain ⟨i, hi, hc⟩ := bad
  have neg : ∀ Y : Finset I, (∏ j ∈ toggle i Y, c j) = -(∏ j ∈ Y, c j) := by
    intro Y
    by_cases h : i ∈ Y
    · have eq := prod_erase_mul Y c h
      rw [hc, mul_neg_one] at eq
      rw [toggle, if_pos h, ← eq, neg_neg]
    · rw [toggle, if_neg h, prod_insert h, hc, neg_one_mul]
  have closed : ∀ Y ∈ inside S r, toggle i Y ∈ inside S r := by
    intro Y h
    simpa [inside, stays hi] using h
  have e : (∑ Y ∈ inside S r, ∏ j ∈ Y, c j) =
      ∑ Y ∈ inside S r, -(∏ j ∈ Y, c j) := by
    refine sum_bij (fun Y _ => toggle i Y) closed ?_ ?_ ?_
    · intro Y _ Z _ h
      simpa only [toggle_twice] using congrArg (toggle i) h
    · intro Y h
      exact ⟨toggle i Y, closed Y h, toggle_twice i Y⟩
    · intro Y _
      rw [neg Y, neg_neg]
  rw [sum_neg_distrib] at e
  linarith

/-- u includes any weights and the entire auxiliary register. -/
def rowsum (c : I → X → ℝ) (u : X → E) (A : Finset (Finset I)) : E :=
  ∑ Y ∈ A, ∑ x : X, (∏ i ∈ Y, c i x) • u x

theorem fixes (c : I → X → ℝ) (u : X → E) (S : Finset I) (r : ℕ)
    (P : E →ₗ[ℝ] E) (pass : ∀ x, (∀ i ∈ S, c i x ≠ -1) → P (u x) = u x) :
    P (rowsum c u (inside S r)) = rowsum c u (inside S r) := by
  unfold rowsum
  rw [sum_comm, map_sum]
  refine sum_congr rfl ?_
  intro x _
  rw [← sum_smul, map_smul]
  by_cases h : ∃ i ∈ S, c i x = -1
  · rw [cancels (fun i => c i x) S r h, zero_smul, zero_smul]
  · push_neg at h
    rw [pass x h]

theorem shell (c : I → X → ℝ) (u : X → E) (S : Finset I) (r : ℕ)
    (P : E →ₗ[ℝ] E) (pass : ∀ x, (∀ i ∈ S, c i x ≠ -1) → P (u x) = u x)
    (shrink : ∀ v, ‖P v‖ ≤ ‖v‖) :
    ‖P (rowsum c u (inside ∅ r)) - rowsum c u (inside ∅ r)‖ ≤
      2 * ‖rowsum c u (band S r)‖ := by
  have sub : inside S r ⊆ inside ∅ r := by
    intro Y h
    simp only [inside, mem_filter, mem_univ, true_and, union_empty] at h ⊢
    exact le_trans (card_le_card (subset_union_left (s₂ := S))) h
  have split : rowsum c u (inside ∅ r) =
      rowsum c u (band S r) + rowsum c u (inside S r) := by
    exact (sum_sdiff sub).symm
  rw [split, map_add, fixes c u S r P pass, add_sub_add_right_eq_sub]
  exact (norm_sub_le _ _).trans (by linarith [shrink (rowsum c u (band S r))])

/-- A varying set of checked rows is allowed at each step. -/
theorem retained (T : ℕ) (v : ℕ → E) (φ : E) (e : ℝ)
    (step : ∀ j < T, ⟪φ, v j⟫ - ⟪φ, v (j + 1)⟫ ≤ e) :
    ⟪φ, v 0⟫ - T * e ≤ ‖φ‖ * ‖v T‖ := by
  have d : ⟪φ, v 0⟫ - T * e ≤ ⟪φ, v T⟫ := by
    induction T with
    | zero => simp
    | succ T ih =>
        have prev := ih (fun j hj => step j (Nat.lt_succ_of_lt hj))
        rw [Nat.cast_succ]
        linarith only [prev, step T T.lt_succ_self]
  exact d.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))

theorem step_bound (φ v z : E) (P : E →ₗ[ℝ] E)
    (dual : ⟪φ, z⟫ = ⟪P φ, v⟫)
    (unit : ‖v‖ ≤ 1) (e : ℝ) (drift : ‖P φ - φ‖ ≤ e) :
    ⟪φ, v⟫ - ⟪φ, z⟫ ≤ e := by
  rw [dual, ← inner_sub_left]
  apply (le_abs_self _).trans
  apply (abs_real_inner_le_norm _ _).trans
  rw [norm_sub_rev]
  exact (mul_le_of_le_one_right (norm_nonneg _) unit).trans drift

/-- Squared ground amplitude at most a². This also bounds the best
conditional fidelity after a herald when s is the heralded norm. -/
theorem fidelity (a s q d : ℝ) (ha : 0 < a) (hs : 0 ≤ s) (hq : 0 ≤ q)
    (slack : q^2 ≤ 1 - d) (survives : a - a * d / 4 ≤ q * s) :
    a^2 ≤ (1 - d / 2) * s^2 := by
  have hd1 : d ≤ 1 := by nlinarith [sq_nonneg q]
  have hl : 0 ≤ a - a*d/4 := by nlinarith
  have hs' : 0 ≤ q*s := mul_nonneg hq hs
  have sq : (a - a*d/4)^2 ≤ (q*s)^2 :=
    by simpa [pow_two] using mul_le_mul survives survives hl hs'
  have est : a^2 * (1-d/2) ≤ (1-d) * s^2 := by
    nlinarith only [sq, mul_le_mul_of_nonneg_right slack (sq_nonneg s),
      sq_nonneg (a*d)]
  apply le_of_mul_le_mul_right _ (show 0 < 1 - d / 2 by linarith)
  nlinarith only [est, sq_nonneg (s*d)]

end
end RotatedClauseShell

#print axioms RotatedClauseShell.band_width
#print axioms RotatedClauseShell.shell
#print axioms RotatedClauseShell.retained
#print axioms RotatedClauseShell.step_bound
#print axioms RotatedClauseShell.fidelity
