import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Tactic.Linarith

/-!
One exceptional set for every column of the masked clause matrix.
A choice outside the set of positions used so far doubles the number
of distinct available translates. No basis of the generator is supplied.
-/
namespace SparseClauseObservations

open Finset

variable {ι K : Type*} [Fintype ι] [AddGroup K] [DecidableEq K]

def sites (v : ι → K) : Finset ι := univ.filter (fun i => v i ≠ 0)

theorem common (C : Finset (ι → K)) (t R : ℕ)
    (zero : (0 : ι → K) ∈ C)
    (add : ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C)
    (bound : C.card ≤ 2 ^ t) :
    ∃ E : Finset ι, E.card ≤ t * R ∧
        ∀ v ∈ C, (sites v).card ≤ R → sites v ⊆ E := by
  classical
  suffices h : ∀ (r : ℕ) (D : Finset (ι → K)) (A : Finset ι),
      D ⊆ C → C.card ≤ D.card * 2 ^ r → (∀ u ∈ D, sites u ⊆ A) →
      ∃ E : Finset ι, E.card ≤ A.card + r * R ∧
        ∀ v ∈ C, (sites v).card ≤ R → sites v ⊆ E by
    simpa using h t {0} ∅ (by simpa) (by simpa) (by simp [sites])
  intro r
  induction r with
  | zero =>
    intro D A sub sz used
    have eq := eq_of_subset_of_card_le sub (by simpa using sz)
    exact ⟨A, by simp, fun v hv _ => used v (eq.symm ▸ hv)⟩
  | succ r ih =>
    intro D A sub sz used
    by_cases done : ∀ v ∈ C, (sites v).card ≤ R → sites v ⊆ A
    · exact ⟨A, by omega, done⟩
    push_neg at done
    obtain ⟨v, hv, small, miss⟩ := done
    obtain ⟨i, hi, hiA⟩ := not_subset.mp miss
    have untouched : ∀ u ∈ D, u i = 0 := by
      intro u hu
      by_contra h
      exact hiA (used u hu (by simp [sites, h]))
    let U := D.image (fun w => v + w)
    have dis : Disjoint D U := by
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hx'
      have bad := untouched _ hx
      simp [Pi.add_apply, untouched _ hw] at bad
      exact (mem_filter.mp hi).2 bad
    have sz' : C.card ≤ (D ∪ U).card * 2 ^ r := by
      rw [card_union_of_disjoint dis]
      unfold U
      rw [card_image_of_injective D (add_right_injective v)]
      rw [pow_succ] at sz
      nlinarith
    have sub' : D ∪ U ⊆ C := by
      intro x hx
      rcases mem_union.mp hx with h|h
      · exact sub h
      obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact add v hv w (sub hw)
    have used' : ∀ x ∈ D ∪ U, sites x ⊆ A ∪ sites v := by
      intro x hx j hj
      rcases mem_union.mp hx with h|h
      · exact mem_union_left _ (used x h hj)
      obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      by_contra h
      simp only [mem_union, not_or] at h
      have hjv : v j = 0 := by simpa [sites] using h.2
      have hjw : w j = 0 := by
        by_contra h'
        exact h.1 (used w hw (by simp [sites,h']))
      simp [sites, hjv, hjw] at hj
    obtain ⟨E, cost, ok⟩ := ih _ _ sub' sz' used'
    have a := card_union_le A (sites v)
    exact ⟨E, by rw [Nat.succ_mul]; omega, ok⟩

theorem peel (C : Finset (ι → K)) (t R : ℕ)
    (zero : (0 : ι → K) ∈ C)
    (add : ∀ u ∈ C, ∀ v ∈ C, u + v ∈ C)
    (bound : C.card ≤ 2 ^ t) :
    ∃ E : Finset ι, E.card ≤ t * (2 * R) ∧
      ∀ u v : ι → K, u - v ∈ C →
        (sites u).card ≤ R → (sites v).card ≤ R →
        ∀ i ∉ E, u i = v i := by
  classical
  obtain ⟨E, hE, cover⟩ := common C t (2*R) zero add bound
  refine ⟨E, hE, ?_⟩
  intro u v huv hu hv i hi
  have sub : sites (u - v) ⊆ sites u ∪ sites v := by
    intro j hj
    by_contra h
    simp only [mem_union, not_or] at h
    have a : u j = 0 := by simpa [sites] using h.1
    have b : v j = 0 := by simpa [sites] using h.2
    simp [sites, a, b] at hj
  have card : (sites (u-v)).card ≤ 2 * R := by
    have h := card_le_card sub
    have hh := card_union_le (sites u) (sites v)
    omega
  by_contra h
  exact hi (cover (u-v) huv card (by simp [sites, sub_ne_zero.mpr h]))

end SparseClauseObservations

#print axioms SparseClauseObservations.common
#print axioms SparseClauseObservations.peel
