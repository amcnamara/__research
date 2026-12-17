import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
Two finite steps in the simultaneous test of all translations of the old word.
Each frequency on the free fillers has a color modulo the measured rows.
After the signs are absorbed into its coefficients, averaging on a fiber
retains precisely same-color Gram entries. The resulting square weights
on the independent masks admit a short Walsh expansion. A displacement
must fail at least twice outside a small set of masks.
-/
namespace DisplacedAddress
open Finset

variable {I C U K : Type*} [Fintype I] [Fintype C] [DecidableEq C]
  [Fintype U] [Fintype K]

/-- Positivity after deleting cross terms of different colors. -/
theorem colors (g : I → I → ℝ)
    (psd : ∀ a : I → ℝ, 0 ≤ ∑ i, ∑ j, a i * a j * g i j)
    (c : I → C) (w : I → ℝ) :
    0 ≤ ∑ i, ∑ j, if c i = c j then w i * w j * g i j else 0 := by
  classical
  let a (r : C) (i : I) := if r = c i then w i else 0
  have term (i j : I) :
      (if c i = c j then w i * w j * g i j else 0) =
      ∑ r, a r i * a r j * g i j := by
    rw [sum_eq_single (c i)]
    · by_cases h : c i = c j
      · simp [a, h]
      · simp [a, h]
    · intro b _ hb
      simp [a, hb]
    · simp
  simp_rw [term]
  simp_rw [show ∀ i, (∑ j, ∑ r, a r i * a r j * g i j) =
      ∑ r, ∑ j, a r i * a r j * g i j from fun i => sum_comm]
  rw [sum_comm]
  exact sum_nonneg fun r _ => psd (a r)

/-- Short Fourier support bounds the weighted loss even if a mask in
the exceptional ball permits zero loss. The loss already includes g. -/
theorem weighted [Nonempty U] (g loss : U → ℝ)
    (h : ∀ u, 0 ≤ g u)
    (cost : ∀ u, 0 ≤ loss u)
    (ch : K → U → ℝ)
    (bounded : ∀ k u v, ch k u * ch k v ≤ 1)
    (expansion : ∀ u, Fintype.card U * g u =
      ∑ k, ∑ v, ch k u * ch k v * g v)
    (bad : Finset U)
    (small : (2 : ℝ) * bad.card * Fintype.card K ≤ Fintype.card U)
    (away : ∀ u ∉ bad, 2 * g u ≤ loss u) :
    ∑ u, g u ≤ ∑ u, loss u := by
  classical
  have pointwise (u : U) :
      (Fintype.card U : ℝ) * g u ≤ Fintype.card K * ∑ v, g v := by
    rw [expansion]
    calc
      _ ≤ ∑ _k : K, ∑ v, g v := by
        apply sum_le_sum
        intro k _
        exact sum_le_sum fun v _ =>
          (mul_le_mul_of_nonneg_right (bounded k u v) (h v)).trans_eq (one_mul _)
      _ = _ := by simp
  have bound : (Fintype.card U : ℝ) * (∑ u ∈ bad, g u)
      ≤ (bad.card : ℝ) * (Fintype.card K * ∑ v, g v) := by
    rw [mul_sum]
    exact (sum_le_sum fun i _ => pointwise i).trans_eq (by simp)
  have pos : (0 : ℝ) < Fintype.card U := by
    exact_mod_cast Fintype.card_pos
  have twice : 2 * (∑ u ∈ bad, g u) ≤ ∑ v, g v := by
    apply le_of_mul_le_mul_left _ pos
    have data := mul_le_mul_of_nonneg_right small (sum_nonneg (s := univ) fun i _ => h i)
    linarith only [bound, data]
  have all := sum_le_sum (s := (univ : Finset U)) (f := fun u => 2 * g u)
    (g := fun u => loss u + if u ∈ bad then 2 * g u else 0) (by
      intro u _
      by_cases hu : u ∈ bad
      · simpa [hu] using (le_add_of_nonneg_left (cost u) (a := 2 * g u))
      · simpa [hu] using away u hu)
  rw [sum_add_distrib, ← mul_sum, ← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum] at all
  linarith only [all, twice]

#print axioms colors
#print axioms weighted
end DisplacedAddress
