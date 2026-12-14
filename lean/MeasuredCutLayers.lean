import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MeasuredCutLayers
open Finset

/-- Each cut pays its own integer cost at most once per level.
The lower counts come from a common minimizing gap on one retained tape. -/
theorem layers {α : Type} [Fintype α] (n : ℕ) (w : α → ℕ)
    (h : ∀ t < n, 6*n ≤ ((univ : Finset α).filter (fun j => t < w j)).card +
        3*(t+1) + 1) :
    (3*n - 1)^2 ≤ 2 * ∑ j, w j := by
  cases n with
  | zero => simp
  | succ k =>
    have pay (j : α) : (∑ t ∈ range (k+1), if t < w j then 1 else 0) ≤ w j := by
      rw [sum_boole]
      simp only [Nat.cast_id]
      apply le_trans _ (card_range (w j)).le
      exact card_le_card (fun _ ht => mem_range.mpr (mem_filter.mp ht).2)
    have budget :
        (∑ t ∈ range (k+1), ((univ : Finset α).filter (fun j => t < w j)).card)
        ≤ ∑ j, w j := by
      have hpay := sum_le_sum (s := univ) (fun j _ => pay j)
      rw [sum_comm] at hpay
      simpa only [sum_boole, Nat.cast_id] using hpay
    have bound := sum_le_sum (s := range (k+1)) (fun t ht => h t (mem_range.mp ht))
    rw [sum_const, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
        sum_const, card_range] at bound
    simp only [nsmul_eq_mul, Nat.cast_id, mul_one] at bound
    have gauss := sum_range_id_mul_two (k+1)
    rw [Nat.add_sub_cancel] at gauss
    rw [show 3*(k+1)-1 = 3*k+2 by omega]
    nlinarith

/-- Force the level counts from the actual cut prices and a lower bound
on every candidate gap. The coincident cuts in gap are essential here. -/
theorem force (m n A : ℕ) (u v w : ℕ → ℕ) (hm : 0 < m)
    (u0 : u 0 = 0) (vm : v m = 0)
    (gap : ∀ i j, i ≤ j → j ≤ m → 6*(n+A) ≤ 3 * max (u i) (v j) + (j-i))
    (cost : ∀ k, 0 < k → k < m →
        min m (min (u k) (min (v k) (max (u k) (v k) / 2))) ≤ w k + A) :
    (3*n-1)^2 ≤ 2 * ∑ j : Fin (m+1), w j.val := by
  apply layers n (fun j : Fin (m+1) => w j.val)
  intro t ht
  let r := t + 1 + A
  let right := (Icc 1 m).filter fun i => v i < r
  have hr : right.Nonempty := by
    refine ⟨m, mem_filter.mpr ⟨mem_Icc.mpr ⟨hm, le_rfl⟩, ?_⟩⟩
    omega
  let j := right.min' hr
  have vr := mem_filter.mp (show j ∈ right from min'_mem right hr)
  obtain ⟨hj, hjm⟩ := mem_Icc.mp vr.1
  let left := (range j).filter fun i => u i < r
  have hl : left.Nonempty := by
    refine ⟨0, mem_filter.mpr ⟨mem_range.mpr hj, ?_⟩⟩
    omega
  let i := left.max' hl
  have ul := mem_filter.mp (show i ∈ left from max'_mem left hl)
  have hij := mem_range.mp ul.1
  let paid := (univ : Finset (Fin (m+1))).filter fun x => t < w x.val
  have included : Ioo i j ⊆ paid.image Fin.val := by
    intro k hk
    obtain ⟨ik,kj⟩ := mem_Ioo.mp hk
    have uk : r ≤ u k := by
      by_contra! h
      have x : k ∈ left := mem_filter.mpr ⟨mem_range.mpr kj, h⟩
      exact (not_le.mpr ik) (le_max' left k x)
    have vk : r ≤ v k := by
      by_contra! h
      have x : k ∈ right := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, h⟩
      exact (not_le.mpr kj) (min'_le right k x)
    have full := gap 0 m (by omega) le_rfl
    have localGap := gap k k le_rfl (by omega)
    have ck := cost k (by omega) (by omega)
    have paidK : t < w k := by omega
    exact mem_image.mpr ⟨⟨k, by omega⟩, mem_filter.mpr ⟨mem_univ _, paidK⟩, rfl⟩
  have count := (card_le_card included).trans card_image_le
  rw [Nat.card_Ioo] at count
  have length := gap i j hij.le hjm
  change 6*n ≤ paid.card + 3*(t+1) + 1
  omega

#print axioms layers
#print axioms force
end MeasuredCutLayers
