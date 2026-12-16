import FrozenSamplerDominance

/-!
Almost all tapes admit exactly the same singleton. This allows a
nondeterministic circuit to present a majority of witnesses. Agreement
between two exact draws alone would not ensure that other offers on
those tapes cannot change the answer.
-/
namespace FrozenSampler
open Finset
open scoped Classical

variable {Ω I V : Type} [Fintype Ω]
local notation "M" => Fintype.card Ω

theorem goodAnchor (p : Ω → Prop) (r : Ω → Ω → Prop)
    (dense : 32 * cost p ≤ M) (pair : 8 * cost₂ r < M * M) :
    ∃ u, p u ∧ 15 * cost (r u) < 2 * M := by
  by_contra none
  have localBound (u : Ω) : 2 * M ≤ 2 * M * miss (p u) + 15 * cost (r u) := by
    by_cases hu : p u
    · exact le_add_left (Nat.le_of_not_lt fun h => none ⟨u, hu, h⟩)
    · simp [miss, hu]
  have sum := Finset.sum_le_sum (s := univ) fun u _ => localBound u
  simp only [Finset.sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← Finset.mul_sum] at sum
  change M * (2 * M) ≤ 2 * M * cost p + 15 * cost₂ r at sum
  rw [mul_left_comm M 2, mul_assoc 2 M] at sum
  have s := Nat.mul_le_mul_left M dense
  rw [mul_left_comm M 32] at s
  omega

theorem oneRow (a : Ω → V → Prop) (r : V → V → Prop)
    (diag : ∀ x y, r x y → x = y)
    (dense : 32 * cost (fun u => ∃ x, a u x) ≤ M)
    (pair : 8 * cost₂ (fun u v => ∀ x y, a u x → a v y → r x y) < M * M) :
    ∃ x, 6 * cost (fun v => ∀ y, a v y ↔ y = x) < M := by
  let ok := fun u v => ∀ x y, a u x → a v y → r x y
  obtain ⟨u, ⟨x, hx⟩, hu⟩ := goodAnchor _ ok dense pair
  refine ⟨x, ?_⟩
  have h (v : Ω) : miss (∀ y, a v y ↔ y = x) ≤
      miss (∃ y, a v y) + miss (ok u v) := by
    by_cases he : ∃ y, a v y
    · by_cases hv : ok u v
      · have unique (y) (hy : a v y) : y = x := (diag _ _ (hv _ _ hx hy)).symm
        obtain ⟨y, hy⟩ := he
        have full (z) : a v z ↔ z = x :=
          ⟨unique _, fun hz => (hz.trans (unique _ hy).symm).symm ▸ hy⟩
        simp [miss, full]
      · simp only [miss, if_neg hv]
        split <;> omega
    · simp only [miss, if_neg he]
      split <;> omega
  have tot := Finset.sum_le_sum (s := univ) fun v _ => h v
  rw [sum_add_distrib] at tot
  change cost (fun v => ∀ y, a v y ↔ y = x) ≤
    cost (fun v => ∃ y, a v y) + cost (ok u) at tot
  omega

theorem legalSingletons (a : I → Ω → V → Prop) (r : I → I → V → V → Prop)
    (diag : ∀ i x y, r i i x y → x = y)
    (dense : ∀ i, 32 * cost (fun u => ∃ x, a i u x) ≤ M)
    (pair : ∀ i j, 8 * cost₂ (fun u v => ∀ x y,
      a i u x → a j v y → r i j x y) < M * M) :
    ∃ x : I → V, (∀ i, 6 * cost (fun v => ∀ y, a i v y ↔ y = x i) < M)
      ∧ ∀ i j, r i j (x i) (x j) := by
  have rows (i) := oneRow (a i) (r i i) (diag i) (dense i) (pair i i)
  let x := fun i => Classical.choose (rows i)
  let ok := fun i v => ∀ y, a i v y ↔ y = x i
  have good (i) : 6 * cost (ok i) < M := Classical.choose_spec (rows i)
  refine ⟨x, good, ?_⟩
  intro i j
  by_contra bad
  have all := union_three (ok i) (ok j)
    (fun u v => ∀ z w, a i u z → a j v w → r i j z w) (by
      intro u v hu hv both
      exact bad (both _ _ ((hu _).mpr rfl) ((hv _).mpr rfl)))
  have upper (i : I) : 6 * (M * cost (ok i)) ≤ M * M := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_of_lt (good i))
  have hi := upper i
  have hj := upper j
  have hpair := pair i j
  omega

#print axioms goodAnchor
#print axioms oneRow
#print axioms legalSingletons
end FrozenSampler
