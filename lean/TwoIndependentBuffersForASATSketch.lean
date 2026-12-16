import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.Linarith

namespace TwoBuffers

variable {K I V : Type*} [Field K] [AddCommGroup V] [Module K V]

private theorem replace_one [DecidableEq I] {w : I → V}
    (ok : LinearIndependent K w) (i : I) (x : V)
    (fresh : x ∉ Submodule.span K (w '' (Set.univ \ {i}))) :
    LinearIndependent K (Function.update w i x) := by
  let s : Set I := Set.univ \ {i}
  have skip : i ∉ s := by simp [s]
  have ins : insert i s = Set.univ := by
    ext j
    by_cases t : j = i <;> simp [s, t]
  have eq : Set.EqOn w (Function.update w i x) s := by
    intro j hj
    have h : j ≠ i := hj.2
    exact (Function.update_of_ne h x w).symm
  rw [← linearIndepOn_univ, ← ins, linearIndepOn_insert skip]
  refine ⟨(ok.linearIndepOn.mono (Set.subset_univ _)).congr eq, ?_⟩
  rw [Function.update_self, ← Set.image_congr eq]
  exact fresh

/-- Split each selected diagonal column into one of its two halves. Old
columns on either side of the direct sum have a zero opposite half and
therefore cannot move. No rank is lost, even when a side is already full. -/
theorem choose_halves [Fintype I] (u v : I → V)
    (both : LinearIndependent K (fun i => u i + v i)) :
    ∃ w : I → V, LinearIndependent K w ∧ ∀ i, w i = u i ∨ w i = v i := by
  classical
  suffices aux : ∀ S : Finset I, ∃ w : I → V, LinearIndependent K w ∧
      (∀ i ∈ S, w i = u i ∨ w i = v i) ∧ (∀ i ∉ S, w i = u i + v i) by
    obtain ⟨w, hw, t, _⟩ := aux Finset.univ
    exact ⟨w,hw, fun i => t i (Finset.mem_univ _)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨_,both,by simp,fun _ _ => rfl⟩
  | @insert i S skip ih =>
    obtain ⟨w,hw,pre,rest⟩ := ih
    let U := Submodule.span K (w '' (Set.univ \ {i}))
    have outside : w i ∉ U := linearIndependent_iff_not_mem_span.mp hw i
    have pick : ∃ x, (x = u i ∨ x = v i) ∧ x ∉ U := by
      by_cases h : u i ∈ U
      · exact ⟨v i,.inr rfl,fun q => outside ((rest i skip).symm ▸ U.add_mem h q)⟩
      · exact ⟨u i,.inl rfl,h⟩
    obtain ⟨x, alt, hx⟩ := pick
    refine ⟨_, replace_one hw i x hx, ?_, ?_⟩
    · intro j hj
      by_cases h : j = i
      · subst j
        rw [Function.update_self]
        exact alt
      · rw [Function.update_of_ne h]
        exact pre j ((Finset.mem_insert.mp hj).resolve_left h)
    · intro j hj
      rw [Finset.mem_insert, not_or] at hj
      rw [Function.update_of_ne hj.1]
      exact rest j hj.2

/-- Keep every old position that already lies on a single side. A zero
replacement would contradict independence. -/
theorem split [Fintype I] (u v : I → V)
    (both : LinearIndependent K (fun i => u i + v i)) :
    ∃ w : I → V, LinearIndependent K w ∧ (∀ i, w i = u i ∨ w i = v i) ∧
      ∀ i, (u i = 0 ∨ v i = 0) → w i = u i + v i := by
  obtain ⟨w, ok, choose⟩ := choose_halves u v both
  refine ⟨w, ok, choose, ?_⟩
  intro i h
  rcases h with left | right <;> rcases choose i with a | a
  · exact False.elim (ok.ne_zero i (a.trans left))
  · rw [a, left, zero_add]
  · rw [a, right, add_zero]
  · exact False.elim (ok.ne_zero i (a.trans right))

/-- All uncollected positions at a step touch another member of the
current batch. At the end the residual positions may touch any still
unfrozen variable. Each side of the direct sum pays one sketch rank. -/
theorem frozen_count (n rank reserve left right blocked finalLoss : ℕ)
    (first : left ≤ rank) (second : right ≤ rank)
    (cover : 7 * n ≤ 8 * (left + right + reserve + blocked + finalLoss)) :
    7 * n ≤ 16 * rank + 8 * (reserve + blocked + finalLoss) := by
  omega

#print axioms split
#print axioms frozen_count

#print axioms choose_halves

end TwoBuffers
