import PhysicalPnp.ClauseSpectralSupport
import PhysicalPnp.RationalLeastSquares

/-! Infer a low-support energy histogram certificate from the public moments.
A successful certificate reports a provably exact model count. The test never
receives a spectrum, trial root list, or satisfying assignment. -/

namespace PhysicalPnp.ClauseSpectralCount

open LocalReferenceSpin (Formula)
open RationalNegativeDirection (quad)
open ClauseSpectralPenalty (penalty)
open ClauseSpectralSupport (levels)
open ClauseSpectralCompleteness (modelCount)

def certificate (F : Formula n) (d : ℕ) :=
  RationalLeastSquares.normalized d (RationalNegativeDirection.table (penalty F d))

def count (F : Formula n) (d : ℕ) : Option ℚ :=
  let A := RationalNegativeDirection.table (penalty F d)
  let c := RationalLeastSquares.normalized d A
  if quad A c=0 then some (ClauseSpectralSearch.score F d c []) else none

theorem certificate_zero (F : Formula n) (d : ℕ) :
    quad (penalty F d) (certificate F d) = 0 ↔ (levels F).card≤d := by
  have unit : certificate F d 0=1 := RationalLeastSquares.constant_term ..
  constructor
  · exact ClauseSpectralSupport.faithful F d _ unit
  · intro small
    obtain ⟨c,one,zero⟩ := ClauseSpectralSupport.possible F d small
    have opt := RationalLeastSquares.optimal d (penalty F d)
      (FilteredEnergyTrace.symmetric d _) (ClauseSpectralPenalty.nonnegative F d) c one
    rw [zero] at opt
    simpa only [certificate,RationalNegativeDirection.table_eq] using
      le_antisymm opt (ClauseSpectralPenalty.nonnegative F d _)

theorem result (F : Formula n) (d : ℕ) :
    count F d = if (levels F).card≤d then some (modelCount F:ℚ) else none := by
  have unit : certificate F d 0=1 := RationalLeastSquares.constant_term ..
  change (if quad (RationalNegativeDirection.table (penalty F d)) (certificate F d)=0
      then some (ClauseSpectralSearch.score F d (certificate F d) []) else none)=_
  rw [RationalNegativeDirection.table_eq]
  by_cases small : (levels F).card≤d
  · have zero := (certificate_zero F d).mpr small
    simp only [if_pos small,if_pos zero,ClauseSpectralPenalty.exact_count F d _ unit zero]
  · simp only [if_neg small,if_neg (fun h => small ((certificate_zero F d).mp h))]

theorem returned (F : Formula n) (d : ℕ) (r : ℚ) (hit : count F d=some r) : r=(modelCount F:ℚ) := by
  rw [result] at hit
  split at hit
  · exact (Option.some.inj hit).symm
  · contradiction

theorem certified_no (F : Formula n) (d : ℕ) (hit : count F d=some 0) :
    ∀ cut,0 ≤ IsingImprovement.weight F cut := by
  have none : modelCount F=0 := by exact_mod_cast (returned F d 0 hit).symm
  intro cut
  by_contra! neg
  let x := IsingImprovement.modelOfCut F cut neg
  have pos := (ClauseSpectralCompleteness.count_pos F).mpr ⟨x.val,x.property⟩
  omega

theorem counted_full (F : Formula n) : count F (F.length-1)=some (modelCount F:ℚ) := by
  rw [result,if_pos]
  have inside : levels F ⊆ Finset.Icc 2 F.length := by
    intro e he
    obtain ⟨⟨x,rfl⟩,high⟩ := (ClauseSpectralSupport.mem_levels F _).mp he
    exact Finset.mem_Icc.mpr ⟨high,List.length_filter_le _ _⟩
  simpa [Nat.card_Icc] using Finset.card_le_card inside

end PhysicalPnp.ClauseSpectralCount
