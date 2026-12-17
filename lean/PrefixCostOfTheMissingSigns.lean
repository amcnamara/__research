import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
Second moments for guessing which physical slots to leave unread.
A hit is a path meeting the quota and the two partial-sum barriers.
Count unnormalized expectations on a finite common tape.
-/
namespace PrefixCostOfTheMissingSigns

open Finset

variable {P Ω : Type*} [Fintype P] [Fintype Ω]

theorem enough (hit : P → Ω → ℝ)
    (M : ℝ)
    (pair : ∀ p, ∑ t, hit p t * (∑ q, hit q t) ≤ M * ∑ t, hit p t)
    (nonzero : 0 < ∑ t, ∑ p, hit p t) :
    ∑ t, ∑ p, hit p t ≤
        M * ∑ t, (if (∑ p, hit p t) ≠ 0 then (1:ℝ) else 0) := by
  let f t := ∑ p, hit p t
  let b (t : Ω) : ℝ := if f t ≠ 0 then 1 else 0
  have moment : ∑ t, f t ^ 2 ≤ M * ∑ t, f t := by
    calc
      _ = ∑ p, ∑ t, hit p t * f t := by
        rw [sum_comm (s := (univ : Finset P))]
        simp_rw [← sum_mul, sq]
        rfl
      _ ≤ ∑ p, M * ∑ t, hit p t := sum_le_sum (fun p _ => pair p)
      _ = _ := by rw [← mul_sum, sum_comm (s := (univ : Finset P))]
  have one (t : Ω) : b t * f t = f t := by
    by_cases h : f t = 0 <;> simp [b, h]
  have sqb (t : Ω) : b t ^ 2 = b t := by
    by_cases h : f t = 0 <;> simp [b, h]
  have nnb (t : Ω) : 0 ≤ b t := by
    unfold b
    split <;> norm_num
  have sqsum : (∑ t, f t)^2 ≤ (∑ t, b t) * (M * ∑ t, f t) := by
    have h := sum_mul_sq_le_sq_mul_sq univ b f
    simp_rw [one, sqb] at h
    exact h.trans (mul_le_mul_of_nonneg_left moment (sum_nonneg fun t _ => nnb t))
  rw [sq, ← mul_assoc, mul_comm _ M] at sqsum
  exact le_of_mul_le_mul_right sqsum nonzero

#print axioms enough

variable {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
  [DecidableEq I] [DecidableEq C]

private theorem cells {T : Type*} [Fintype T] [DecidableEq T] (p : V → T) :
    ∑ v, ((univ.filter fun x => p x = p v).card : ℝ)⁻¹ =
        ∑ c, if ∃ v, p v = c then (1 : ℝ) else 0 := by
  rw [← sum_fiberwise univ p]
  refine sum_congr rfl ?_
  intro c _
  let s := univ.filter fun x => p x = c
  have eq : (∑ v ∈ s, ((univ.filter fun x => p x = p v).card : ℝ)⁻¹)
      = ∑ _v ∈ s, (s.card : ℝ)⁻¹ := by
    apply sum_congr rfl
    intro v hv
    rw [(mem_filter.mp hv).2]
  rw [eq, sum_const, nsmul_eq_mul]
  split
  · next h =>
    obtain ⟨v, e⟩ := h
    have hs : s.Nonempty := ⟨v, mem_filter.mpr ⟨mem_univ _, e⟩⟩
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (card_pos.mpr hs).ne')
  · next h =>
    have hs : s = ∅ := not_nonempty_iff_eq_empty.mp fun ⟨v, hv⟩ =>
      h ⟨v, (mem_filter.mp hv).2⟩
    simp [hs]

/-- At a fixed shuffle and measurement, replay each possible earlier
description. A leaf selected by a description can only shrink, but
the reciprocal charge summed within that leaf remains one. -/
theorem replay (code : V → I) (readout : I → V → C) :
    ∑ v, ((univ.filter fun x => (code x, readout (code x) x) =
        (code v, readout (code v) v)).card : ℝ)⁻¹ ≤
    ∑ i, ∑ v, ((univ.filter fun x => readout i x = readout i v).card : ℝ)⁻¹ := by
  classical
  rw [cells (fun v => (code v, readout (code v) v)), Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => ?_
  rw [cells (readout i)]
  refine sum_le_sum fun c _ => ?_
  split
  · next h =>
    obtain ⟨v, hv⟩ := h
    have e := Prod.mk.inj hv
    rw [if_pos (show ∃ x, readout i x = c from ⟨v, e.1 ▸ e.2⟩)]
  · split <;> norm_num

#print axioms replay

end PrefixCostOfTheMissingSigns
