import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

namespace ColourDensity

open Finset
open scoped Classical

variable {I A : Type*} [Fintype I] [Fintype A]

/-- Keep the rejected words agreeing with the prescribed blocks. -/
noncomputable def part (E : Finset (I → A)) (S : Finset I) (x : I → A) :=
  E.filter fun y => ∀ i ∈ S, y i = x i

theorem part_card (E : Finset (I → A)) (S : Finset I) (x : I → A) :
    (part E S x).card * (Fintype.card A)^S.card ≤
    (Fintype.card A)^(Fintype.card I) := by
  classical
  let f := fun y : I → A => fun i : {i // i ∉ S} => y i
  have inj : (part E S x).toSet.InjOn f := by
    intro y hy z hz eq
    funext i
    by_cases hi : i ∈ S
    · exact ((mem_filter.mp hy).2 i hi).trans ((mem_filter.mp hz).2 i hi).symm
    · exact congrFun eq ⟨i,hi⟩
  have card : (part E S x).card ≤ Fintype.card ({i // i ∉ S} → A) := by
    rw [← card_image_of_injOn inj]
    exact card_le_univ _
  have c : Fintype.card {i // i ∉ S} = Fintype.card I - S.card := by
    rw [Fintype.card_subtype_compl (fun i => i ∈ S)]
    simp
  rw [Fintype.card_fun, c] at card
  refine le_trans (Nat.mul_le_mul_right _ card) ?_
  rw [← pow_add,Nat.sub_add_cancel (card_le_univ S)]

/-- If rejection is too frequent, one can fix blocks with more than d left
and bound every further j-block probability by four to the j times its
original product probability. The inequality even compares fibres over
incompatible fixed values. -/
theorem restore [Nonempty A] (E : Finset (I → A)) (d : ℕ)
    (many : (Fintype.card A)^(Fintype.card I) * 4^d <
      E.card * 4^(Fintype.card I)) :
    ∃ S : Finset I, ∃ x : I → A,
      d < Fintype.card I - S.card ∧ 0 < (part E S x).card ∧
      ∀ (T : Finset I) (y : I → A) (j : ℕ), T.card = S.card + j →
        (part E T y).card * (Fintype.card A)^j ≤ (part E S x).card * 4^j := by
  classical
  let b := Fintype.card I
  let q := Fintype.card A
  let w := fun p : Finset I × (I → A) =>
    (part E p.1 p.2).card * q^p.1.card * 4^(b-p.1.card)
  obtain ⟨⟨S,x⟩,_,big⟩ := exists_max_image univ w univ_nonempty
  have start : E.card * 4^b ≤ w (S,x) := by
    have first := big (∅,x) (mem_univ _)
    simpa [w,part] using first
  have h : q^b * 4^d < w (S,x) := lt_of_lt_of_le many start
  change q^b * 4^d < (part E S x).card * q^S.card * 4^(b-S.card) at h
  have live : 0 < (part E S x).card := by
    by_contra notpos
    have empty : (part E S x).card = 0 := by omega
    simp [empty] at h
  have free : d < b - S.card := by
    by_contra small
    have lots := Nat.le_of_not_gt small
    exact (not_le.mpr h) (Nat.mul_le_mul (part_card E S x) (Nat.pow_le_pow_right (by decide) lots))
  refine ⟨S,x,free,live,?_⟩
  intro T y j hj
  have ht : T.card ≤ b := card_le_univ _
  have eq : b - S.card = (b - T.card) + j := by omega
  have max := big (T,y) (mem_univ _)
  change (part E T y).card * q^T.card * 4^(b-T.card) ≤
    (part E S x).card * q^S.card * 4^(b-S.card) at max
  have qp : 0 < q := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos (Nat.pow_pos (n := S.card) qp)
    (Nat.pow_pos (n := b - T.card) (show 0 < 4 by decide)))
  rw [eq, pow_add, show q^T.card=q^S.card * q^j by rw [hj, pow_add]] at max
  change (part E T y).card * q^j * (q^S.card * 4^(b-T.card)) ≤ _
  convert max using 1 <;> ring

#print axioms part_card
#print axioms restore

end ColourDensity
