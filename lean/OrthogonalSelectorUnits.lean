import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Push

namespace OrthogonalSelectorUnits

variable {R ι : Type} [CommRing R]

theorem odd_square (u : ι → R) (hchar : (1:R)+1=0)
    (hu : ∀ i, u i * u i = 1)
    (word : List ι) :
    (word.map u).sum * (word.map u).sum = if word.length % 2 = 1 then 1 else 0 := by
  have hdouble (x : R) : x+x = 0 := by
    simpa [add_mul] using congrArg (fun y : R => y*x) hchar
  induction word with
  | nil => simp
  | cons i as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    rw [add_mul, mul_add, mul_add, hu, mul_comm (List.map u as).sum, ih]
    rw [← add_assoc, add_assoc (1:R), hdouble, add_zero]
    split <;> split <;> first | omega | assumption | exact hchar | simp

def packet [Fintype ι] (u : ι → R) (flags : ι → Bool) :=
  ∑ j, if flags j then u j else 0

theorem read_one [Fintype ι] (φ : R →+ ZMod 2) (u : ι → R)
    (h : ∀ j, φ (u j * u j) = 1)
    (cross : ∀ j i, j ≠ i → φ (u j * u i) = 0)
    (flags : ι → Bool) (i : ι) :
    φ (packet u flags * u i) = if flags i then 1 else 0 := by
  rw [packet, Finset.sum_mul, map_sum, Finset.sum_eq_single i]
  · split <;> simp [h]
  · intro j _ ne
    split <;> simp [cross j i ne]
  · simp

theorem size [Fintype ι] [Fintype R] (K : ℕ) (card : Fintype.card R = 2^K)
    (φ : R →+ ZMod 2) (u : ι → R)
    (h : ∀ j, φ (u j * u j) = 1)
    (cross : ∀ j i, j ≠ i → φ (u j * u i) = 0) :
    Fintype.card ι ≤ K := by
  classical
  have inj : Function.Injective (packet u) := by
    intro a b hab
    funext i
    have h1 := read_one φ u h cross a i
    rw [hab, read_one φ u h cross] at h1
    cases h2 : a i <;> cases h3 : b i <;> simp_all only [Bool.false_eq_true, if_false,
      if_true, zero_ne_one, one_ne_zero, not_false_eq_true]
  have H := Fintype.card_le_of_injective (packet u) inj
  rw [Fintype.card_fun, Fintype.card_bool, card] at H
  apply Nat.le_of_not_gt
  intro he
  exact Nat.not_le_of_gt (Nat.pow_lt_pow_right (by decide : 1 < 2) he) H

#print axioms odd_square
#print axioms read_one
#print axioms size
end OrthogonalSelectorUnits
