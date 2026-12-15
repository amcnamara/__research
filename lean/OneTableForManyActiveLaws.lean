import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CompactFusion.Rounding

open scoped Classical

variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def middle (x : J → ℝ) := Finset.univ.filter (fun j => 0 < x j ∧ x j < 1)

theorem direction (v : J → I → ℝ) (s : Finset J) (long : Fintype.card I < s.card) :
    ∃ c : J → ℝ, (∃ j, c j ≠ 0) ∧ (∀ j, c j ≠ 0 → j ∈ s) ∧
      (∀ i, ∑ j, c j * v j i = 0) := by
  have dep : ¬ LinearIndependent ℝ (fun j : s => v j) := by
    intro indep
    have le := indep.fintype_card_le_finrank
    rw [Fintype.card_coe, Module.finrank_pi] at le
    exact (not_le.mpr long) le
  obtain ⟨d,hd,k,hk⟩ := Fintype.not_linearIndependent_iff.mp dep
  let c (j : J) := if h : j ∈ s then d ⟨j,h⟩ else 0
  refine ⟨c, ⟨k, by simpa [c,k.property] using hk⟩, ?_, ?_⟩
  · intro j nz
    by_contra hj
    exact nz (by simp [c,hj])
  · intro i
    rw [← Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by simp [c,hj]),
      ← Finset.sum_attach]
    have hi := congrFun hd i
    rw [Finset.sum_apply, Finset.univ_eq_attach] at hi
    simpa [c] using hi

/-- Preserve every signed moment, including the total if included. -/
theorem corner (v : J → I → ℝ) (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ∃ x : J → ℝ, (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ i, ∑ j, x j * v j i = p * ∑ j, v j i) ∧
      (middle x).card ≤ Fintype.card I := by
  let good (x : J → ℝ) := (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ i, ∑ j, x j * v j i = p * ∑ j, v j i)
  have nonempty : ∃ n : ℕ, ∃ x, good x ∧ (middle x).card = n := by
    refine ⟨_, (fun _ => p), ⟨fun _ => hp, ?_⟩, rfl⟩
    exact fun i => (Finset.mul_sum _ _ _).symm
  obtain ⟨x, ⟨hx,hv⟩, least⟩ := Nat.find_spec nonempty
  refine ⟨x,hx,hv,?_⟩
  by_contra! many
  obtain ⟨c,⟨k,hk⟩,inside,kernel⟩ := direction v _ many
  let hit (j : J) := if 0 < c j then (1 - x j) / c j else x j / (-c j)
  let s := Finset.univ.filter fun j => c j ≠ 0
  obtain ⟨a,ha,hmin⟩ := s.exists_min_image hit ⟨k, by simp [s,hk]⟩
  have nz := (Finset.mem_filter.mp ha).2
  have tpos : 0 ≤ hit a := by
    dsimp [hit]
    split
    · exact div_nonneg (by linarith [(hx a).2]) (by linarith)
    · exact div_nonneg (hx a).1 (by linarith)
  let y (j : J) := x j + hit a * c j
  have small : middle y ⊂ middle x := by
    constructor
    · intro j hj
      by_cases hz : c j = 0
      · simpa [middle,y,hz] using hj
      · exact inside j hz
    · intro le
      have bad := (Finset.mem_filter.mp (le (inside a nz))).2
      dsimp [y,hit] at bad
      split at bad
      · rw [div_mul_cancel₀ (1 - x a) nz] at bad
        linarith
      · have eq := div_mul_cancel₀ (x a) (neg_ne_zero.mpr nz)
        linarith
  have hy : good y := by
    constructor
    · intro j
      by_cases hz : c j = 0
      · simpa [y,hz] using hx j
      have cap : hit a ≤ hit j := hmin j (by simp [s,hz])
      have lo := (hx j).1
      have hi := (hx j).2
      dsimp [y]
      rcases lt_or_gt_of_ne hz with neg|pos
      · rw [show hit j = x j / (-c j) by simp [hit,not_lt.mpr neg.le]] at cap
        have bound := (le_div_iff₀ (neg_pos.mpr neg)).mp cap
        constructor <;> linarith [mul_nonpos_of_nonneg_of_nonpos tpos neg.le]
      · rw [show hit j = (1-x j) / c j by simp [hit,pos]] at cap
        have bound := (le_div_iff₀ pos).mp cap
        constructor <;> linarith [mul_nonneg tpos pos.le]
    · intro i
      dsimp [y]
      simp_rw [add_mul, mul_assoc (hit a)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, kernel, mul_zero, add_zero, hv]
  have minle := Nat.find_min' nonempty (m := (middle y).card) ⟨y,hy,rfl⟩
  rw [← least] at minle
  exact (not_le.mpr (Finset.card_lt_card small)) minle

/-- Select one block set for a list of active laws with arbitrary weights. -/
theorem common_table (w : I → J → ℝ) (nn : ∀ i j, 0 ≤ w i j)
    (p : ℝ) (hp : 0 ≤ p ∧ p ≤ 1) :
    ∃ H : Finset J, (H.card : ℝ) ≤ p * Fintype.card J + Fintype.card I + 1 ∧
      ∀ i, p * ∑ j, w i j ≤ ∑ j ∈ H, w i j := by
  let v (j : J) : Option I → ℝ
    | none => 1
    | some i => w i j
  obtain ⟨x,hx,mean,few⟩ := corner v p hp
  let H := Finset.univ.filter fun j => 0 < x j
  refine ⟨H, ?_, ?_⟩
  · have total : ∑ j, x j = p * Fintype.card J := by simpa [v] using mean none
    rw [Fintype.card_option] at few
    have le : ((middle x).card : ℝ) ≤ (Fintype.card I : ℝ) + 1 := by
      exact_mod_cast few
    have est : (H.card : ℝ) ≤ ∑ j, x j + ((middle x).card : ℝ) := by
      unfold H middle
      rw [← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro j _
      by_cases pos : 0 < x j
      · by_cases less : x j < 1
        · simp only [pos,less,and_self,if_true]
          linarith
        · simp only [pos,less,and_false,if_true,if_false]
          linarith
      · simpa [pos] using (hx j).1
    linarith
  · intro i
    have eq : ∑ j, x j * w i j = p * ∑ j, w i j := mean (some i)
    rw [← eq]
    unfold H
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro j _
    split
    · exact mul_le_of_le_one_left (nn i j) (hx j).2
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (nn i j)

#print axioms direction
#print axioms corner
#print axioms common_table

end CompactFusion.Rounding
