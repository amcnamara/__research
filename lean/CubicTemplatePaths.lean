import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert

namespace CubicTemplatePaths

open Finset

/-- Select for each label one path witnessing its last appearance.
Each nonterminal label then has a distinct outgoing difference. -/
theorem starts {V D : Type} [DecidableEq V] [DecidableEq D]
    (S : Finset V) (T : Finset D) (root : V) (q : Nat)
    (path : V → Nat → V) (last : V → Nat) (diff : V → V → D)
    (attained : ∀ x ∈ S, last x ≤ q ∧ path x (last x) = x)
    (terminal : ∀ x ∈ S, path x q = root)
    (latest : ∀ x ∈ S, ∀ i ≤ q, i ≤ last (path x i))
    (edge : ∀ x ∈ S, ∀ i < q, path x i ≠ path x (i+1) →
        diff (path x i) (path x (i+1)) ∈ T)
    (unique : ∀ x y z w, x ≠ y → z ≠ w → diff x y = diff z w →
        x = z ∨ (x = w ∧ y = z)) :
    S.card ≤ T.card + 1 := by
  let next := fun x => path x (last x+1)
  have lt : ∀ x ∈ S, x ≠ root → last x < q := by
    intro x hx ne
    obtain ⟨a,b⟩ := attained x hx
    apply Nat.lt_of_le_of_ne a
    intro eq
    apply ne
    rw [eq,terminal x hx] at b
    exact b.symm
  have up : ∀ x ∈ S, x ≠ root → last x < last (next x) := by
    intro x hx ne
    exact latest x hx _ (lt x hx ne)
  have moved : ∀ x ∈ S, x ≠ root → x ≠ next x := by
    intro x hx ne eq
    have bad := up x hx ne
    rw [← eq] at bad
    exact (Nat.lt_irrefl _) bad
  let code := fun x => diff x (next x)
  have enc : Set.MapsTo code ↑(S.erase root) ↑T := by
    intro x hx
    obtain ⟨ne, mem⟩ := mem_erase.mp hx
    have step := edge x mem (last x) (lt x mem ne)
    rw [(attained x mem).2] at step
    exact step (moved x mem ne)
  have inj : Set.InjOn code ↑(S.erase root) := by
    intro x hx y hy same
    obtain ⟨a,b⟩ := mem_erase.mp hx
    obtain ⟨c,d⟩ := mem_erase.mp hy
    rcases unique _ _ _ _ (moved x b a) (moved y d c) same with done | ⟨xy,yx⟩
    · exact done
    · have h := up x b a
      have k := up y d c
      rw [yx] at h
      rw [← xy] at k
      exact False.elim (Nat.lt_asymm h k)
  have bound := card_le_card_of_injOn code enc inj
  by_cases h : root ∈ S
  · rw [card_erase_of_mem h] at bound
    omega
  · rw [erase_eq_of_not_mem h] at bound
    omega

#print axioms starts

end CubicTemplatePaths
