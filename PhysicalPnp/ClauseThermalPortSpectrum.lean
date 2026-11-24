import PhysicalPnp.ClauseThermalPort
import PhysicalPnp.ClauseSpectralThermal

/-! Equal conditional partition polynomials have equal first energy moments
at fugacity one. On a proper ternary device this implies even port degree.
An odd-degree port leaves at least a quarter of a violated-clause unit of
contrast in the two conditional uniform means. -/
namespace PhysicalPnp.ClauseThermalPort

open LocalReferenceSpin (Formula)
open ClauseProductMean (bitMass mass mean)
open ClauseSparseEliminate (occurrences)
open ClauseSpectralThermal (partition euler)
open scoped Polynomial

private theorem pinned_mass (i : Fin n) (b : Bool) (x : Fin n→Bool) :
    mass (pinned i b) x=if x i=b then (1/2:ℚ)^(n-1) else 0 := by
  let f (j : Fin n) := bitMass (pinned i b j) (x j)
  have half (j : Fin n) (hj : j∈Finset.univ.erase i) : f j=1/2 := by
    have diff := Finset.ne_of_mem_erase hj
    cases hv : x j <;> norm_num [f,pinned,diff,hv,bitMass]
  have rest : (∏j ∈ Finset.univ.erase i,f j)=(1/2:ℚ)^(n-1) := by
    rw [Finset.prod_congr rfl half,Finset.prod_const,Finset.card_erase_of_mem (Finset.mem_univ i)]
    simp
  change (∏j,f j)=_
  rw [←Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i),rest]
  cases b <;> cases hv : x i <;> simp [f,pinned,bitMass,hv]

theorem normalized_moment (F : Formula n) (i : Fin n) (b : Bool) :
    mean F (pinned i b)=(1/2:ℚ)^(n-1)*ClauseSpectralSearch.raw F [(i,b)] 1 := by
  rw [ClauseProductMean.mean_eq,ClauseSpectralSearch.raw,ClauseViolationMoments.moment_eq,Nat.cast_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x i=b <;> simp [pinned_mass,ClauseViolationMoments.Extends,h]

theorem same_spectrum_even (F : Formula n) (proper : ClauseLinearProbe.Proper F) (i : Fin n)
    (same : partition F [(i,false)]=partition F [(i,true)]) : Even (ClauseLinearFold.degree F i) := by
  have moments := congrArg (fun p : ℚ[X]=>(euler^[1] p).eval 1) same
  simp only [ClauseSpectralThermal.read] at moments
  apply even_of_neutral F proper i
  rw [normalized_moment,normalized_moment,moments]

theorem odd_gap (F : Formula n) (proper : ClauseLinearProbe.Proper F) (i : Fin n)
    (odd : Odd (ClauseLinearFold.degree F i)) : 1/4≤|mean F (pinned i false)-mean F (pinned i true)| := by
  have gap := response F proper i
  have diff : occurrences F i true≠occurrences F i false := by
    intro equal
    rw [←ClauseSparseEliminate.degree_split,equal] at odd
    obtain ⟨k,h⟩ := odd
    omega
  rcases lt_or_gt_of_ne diff with below|above
  · have h : (occurrences F i true:ℚ)+1≤occurrences F i false := by exact_mod_cast below
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have h : (occurrences F i false:ℚ)+1≤occurrences F i true := by exact_mod_cast above
    rw [abs_of_nonneg (by linarith)]
    linarith

end PhysicalPnp.ClauseThermalPort
