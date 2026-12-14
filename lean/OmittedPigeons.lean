import Mathlib.FieldTheory.ChevalleyWarning
import Mathlib.FieldTheory.Finite.Basic

/- The elementary abelian zero-sum bound, applied to the constant
   readings from pigeon equations. Use one polynomial per report.
   Compare Mathlib.Combinatorics.Additive.ErdosGinzburgZiv. -/
open MvPolynomial Finset

namespace OmittedPigeons

variable {m p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]

set_option maxHeartbeats 1200000 in
theorem omission (a : Fin m → I → ZMod p) (h : Fintype.card I * (p - 1) < m) :
    ∃ S : Finset (Fin m), S.Nonempty ∧ ∀ j, ∑ i ∈ S, a i j = 0 := by
  classical
  haveI : NeZero p := inferInstance
  let f : I → MvPolynomial (Fin m) (ZMod p) :=
    fun j => ∑ i, a i j • (X i) ^ (p - 1)
  have hd : ∑ j, (f j).totalDegree < Fintype.card (Fin m) := by
    calc
      _ ≤ ∑ _ : I, (p - 1) := by
        apply Finset.sum_le_sum
        intro j _
        apply totalDegree_finsetSum_le
        intro i _
        exact (totalDegree_smul_le ..).trans (totalDegree_X_pow ..).le
      _ < _ := by simpa using h
  let R := {x : Fin m → ZMod p // ∀ j, eval x (f j) = 0}
  let origin : R :=
    ⟨0, by intro j; simp [f, (Fact.out : p.Prime).one_lt, tsub_eq_zero_iff_le]⟩
  have many : p ∣ Fintype.card R := char_dvd_card_solutions_of_fintype_sum_lt p hd
  have nonempty : 0 < Fintype.card R := @Fintype.card_pos _ _ ⟨origin⟩
  obtain ⟨x,hx⟩ := Fintype.exists_ne_of_one_lt_card
    ((Fact.out : p.Prime).one_lt.trans_le (Nat.le_of_dvd nonempty many)) origin
  have diff : ∃ i, x.val i ≠ 0 := by
    apply Function.ne_iff.mp
    exact fun he => hx (Subtype.ext he)
  obtain ⟨i,hi⟩ := diff
  refine ⟨univ.filter (fun v => x.val v ≠ 0), ⟨i, mem_filter.mpr ⟨mem_univ i,hi⟩⟩, ?_⟩
  intro j
  simpa [f, ZMod.pow_card_sub_one, Finset.sum_filter] using x.property j

/-- All passing reports have the same values at a proper retained set.
    Realization of this set by a path matching is a separate graph argument. -/
theorem collision (a : Fin m → I → ZMod p) (h : Fintype.card I * (p - 1) < m) :
    ∃ T : Finset (Fin m), T ≠ univ ∧ ∀ j, (∑ i ∈ T, a i j) = ∑ i, a i j := by
  obtain ⟨S, ⟨i,hi⟩, hz⟩ := omission a h
  refine ⟨Sᶜ, ?_, ?_⟩
  · intro eq
    have hm : i ∈ Sᶜ := by rw [eq]; exact mem_univ i
    exact mem_compl.mp hm hi
  · intro j
    simpa [hz j] using sum_add_sum_compl S (fun i => a i j)

end OmittedPigeons

#print axioms OmittedPigeons.omission
#print axioms OmittedPigeons.collision
