import Mathlib.Tactic

/-!
A cut of a graph of connected clusters.  The coarse graph is an
eight-permutation multigraph.  We distinguish directed arcs, including at
coincident endpoints.  The graph construction supplies the indicated count
of boundary edges and the cluster size bound.
-/
namespace CubicMatchingExpanderCut

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Each departing arc ends in a mixed or an empty cluster. The first
class has at most eight arcs per mixed cluster. -/
theorem departures (π : Fin 8 → Equiv.Perm ι) (A : Finset (ι × Fin 8))
    (H : Finset ι) (b : ℕ)
    (outside : (A.filter (fun a => π a.2 a.1 ∉ H)).card ≤ b) :
    A.card ≤ b + 8 * H.card := by
  have h : (A.filter (fun a => π a.2 a.1 ∈ H)).card ≤
      (H ×ˢ (univ : Finset (Fin 8))).card := by
    apply card_le_card_of_injOn (fun a => (π a.2 a.1, a.2))
    · intro a ha
      exact mem_product.mpr ⟨(mem_filter.mp ha).2, mem_univ _⟩
    · rintro ⟨i, c⟩ _ ⟨j, d⟩ _ eq
      obtain ⟨e, rfl⟩ := Prod.mk.inj eq
      exact Prod.ext ((π c).injective e) rfl
  simp only [card_product, card_univ, Fintype.card_fin] at h
  have split := filter_card_add_filter_neg_card_eq_card (s := A) (fun a => π a.2 a.1 ∈ H)
  omega

/-- F full clusters, H mixed clusters, M clusters overall.  The coarse
edge expansion is at least 2/5. -/
theorem expansion (π : Fin 8 → Equiv.Perm ι) (A : Finset (ι × Fin 8))
    (H : Finset ι) (b f m s t B : ℕ)
    (coarse : 2 * min f (m-f) ≤ 5 * A.card)
    (outside : (A.filter (fun a => π a.2 a.1 ∉ H)).card ≤ b)
    (inside : H.card ≤ b) (small : s ≤ t)
    (left : s ≤ B*(f+H.card)) (right : t ≤ B*(m-f)) :
    2*s ≤ 47*B*b := by
  have hk := departures π A H b outside
  have hp : 2 * (min f (m-f) + H.card) ≤ 47 * b := by omega
  have hs : s ≤ B * (min f (m-f) + H.card) := by
    rcases le_total f (m-f) with a | a
    · simpa only [min_eq_left a] using left
    · rw [min_eq_right a]
      exact small.trans (right.trans (Nat.mul_le_mul_left B (Nat.le_add_right _ _)))
  calc
    2*s ≤ 2*(B * (min f (m-f) + H.card)) := Nat.mul_le_mul_left 2 hs
    _ = B*(2 * (min f (m-f) + H.card)) := by ring
    _ ≤ B * (47*b) := Nat.mul_le_mul_left B hp
    _ = 47*B*b := by ring

/-- With opposite majorities, each link must cross or use a minority end. -/
theorem agree (g K L r c b : ℕ) (sg : g ≤ K) (bundle : 6*K ≤ L)
    (rows : r ≤ 3*K+b) (core : c ≤ b) (small : b < g) :
    ¬ L ≤ r+c+b := by omega

/-- Signed rows for an AND. The auxiliaries are fixed in both directions. -/
theorem gate (x y z s t u : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    (1-x+z+s = 1 ∧ 1-y+z+t = 1 ∧ s+t+u = 1) ↔
    (z=x*y ∧ s=x-z ∧ t=y-z ∧ u=1-s-t) := by
  interval_cases x <;> interval_cases y <;> norm_num <;> omega

end CubicMatchingExpanderCut
