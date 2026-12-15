import PublicOrderExposure
import Mathlib.Data.Fintype.Card

/-!
The reading index set is also the set of slots in each of two lists.
The reader sees the chosen public program, not where it occurs.
No ability to compute the adversarial lists is assumed.
-/
namespace PublicWeightedChoice
open Finset

variable {I X : Type*} [Fintype I]

def ones (f : I → Bool) : ℤ :=
  (↑(univ.filter fun i => f i).card : ℤ)

theorem bounds (f : I → Bool) (j : I) :
    (if f j then 1 else 0 : ℤ) ≤ ones f ∧
    ones f ≤ (Fintype.card I : ℤ) - 1 + (if f j then 1 else 0 : ℤ) := by
  let S := univ.filter fun i => f i
  have sub : S ⊆ univ := subset_univ S
  have s := card_le_card sub
  rw [card_univ] at s
  change _ ≤ (S.card : ℤ) ∧ (S.card : ℤ) ≤ _
  cases h : f j with
  | false =>
    have lt : S.card < Fintype.card I := by
      rw [← card_univ]
      apply card_lt_card
      refine ⟨sub, fun g => ?_⟩
      have : j ∈ S := g (mem_univ _)
      simp [S, h] at this
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  | true =>
    have pos := card_pos.mpr (show S.Nonempty from ⟨j, by simp [S, h]⟩)
    simp only [↓reduceIte]
    omega

def split (j : I) (f g : I → Bool) : Prop :=
  let n : ℤ := Fintype.card I
  n * ones f + (n+1) * ones g = n*n + n * (if g j then 1 else 0)

theorem uniform (j : I) (f g : I → Bool) :
    split j f g ↔ ∃ b : Bool, (∀ i, f i = b) ∧ (∀ i, g i = !b) := by
  constructor
  · intro ok
    haveI : Nonempty I := ⟨j⟩
    have pos : 0 < (Fintype.card I : ℤ) := by exact_mod_cast Fintype.card_pos
    rcases PublicOrderExposure.balanced _ (ones f) (ones g) (if g j then 1 else 0)
        pos (by split <;> omega) (bounds g j).1 (bounds g j).2
        (by split <;> omega) ok with ⟨hf,hg⟩ | ⟨hf,hg⟩
    · refine ⟨true, fun i => ?_, fun i => ?_⟩
      · have := (bounds f i).2
        cases e : f i <;> simp [e] at *
        omega
      · have := (bounds g i).1
        cases e : g i <;> simp [e] at *
        omega
    · refine ⟨false, fun i => ?_, fun i => ?_⟩
      · have := (bounds f i).1
        cases e : f i <;> simp [e] at *
        omega
      · have := (bounds g i).2
        cases e : g i <;> simp [e] at *
        omega
  · rintro ⟨b,hf,hg⟩
    cases b <;> simp [split, ones, hf, hg, add_mul]

/-- Either the same reading always succeeds for all forced inputs,
    up to one common inversion, or one table defeats every reading. -/
theorem menu (j : I) (P Q : X → Prop) (A : I → X → Bool)
    (left : ∃ a, P a) (right : ∃ b, Q b) :
    (∀ x y : I → X, (∀ i, P (x i)) → (∀ i, Q (y i)) →
       ∃ i, split j (A i ∘ x) (A i ∘ y)) ↔
    ∃ i, ∃ b : Bool, (∀ a, P a → A i a = b) ∧ (∀ a, Q a → A i a = !b) := by
  obtain ⟨a,ha⟩ := left
  obtain ⟨c,hc⟩ := right
  constructor
  · intro all
    by_contra bad
    have failure (i : I) : ∃ x y, P x ∧ Q y ∧ A i x = A i y := by
      by_contra no
      have diff (x y : X) (hx : P x) (hy : Q y) : A i x ≠ A i y :=
        fun e => no ⟨x,y,hx,hy,e⟩
      refine bad ⟨i,A i a,?_,?_⟩
      · intro x hx
        have u := diff x c hx hc
        have v := diff a c ha hc
        cases e : A i c <;> cases s : A i x <;> cases t : A i a <;>
          simp_all
      · intro y hy
        have u := diff a y ha hy
        cases s : A i y <;> cases t : A i a <;> simp_all
    choose x y hx hy hxy using failure
    obtain ⟨i,h⟩ := all x y hx hy
    obtain ⟨b,h0,h1⟩ := (uniform _ _ _).mp h
    have : b = !b := (h0 i).symm.trans ((hxy i).trans (h1 i))
    cases b <;> contradiction
  · rintro ⟨i,b,h0,h1⟩ x y hx hy
    exact ⟨i,(uniform _ _ _).mpr ⟨b,fun k => h0 _ (hx k),fun k => h1 _ (hy k)⟩⟩

#print axioms bounds
#print axioms uniform
#print axioms menu
end PublicWeightedChoice
