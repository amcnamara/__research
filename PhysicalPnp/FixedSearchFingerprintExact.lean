import PhysicalPnp.QuantumSearchMixedAdviceDensity
import PhysicalPnp.FixedSearchCrossingFiles

/-! Exact or unambiguous one-way equality forces a full-dimensional record,
including arbitrary mixed messages and arbitrary binary POVMs depending on the
receiver's name. No entanglement is pre-shared across the communication cut. -/
namespace PhysicalPnp.FixedSearchFingerprint

open Matrix
open scoped Matrix ComplexOrder
open QuantumSearchMixedAdvice (Density spectral spectral_matrix outer matrix supported)
open FixedSearch.Crossing.Files (Payload)

noncomputable section
variable {X J : Type*} [Fintype X] [Fintype J] [DecidableEq J]

/-- One accepting effect of a binary POVM, with positive rejecting complement. -/
structure Effect (J : Type*) [Fintype J] [DecidableEq J] where
  op : Matrix J J ℂ
  positive : op.PosSemidef
  complement : (1-op).PosSemidef

def ketProbability (E : Effect J) (v : J→ℂ) : ℝ := (star v ⬝ᵥ E.op *ᵥ v).re

def mixedProbability (E : Effect J) (ρ : Density J) := (ρ.op * E.op).trace.re

private theorem zero_action (E : Effect J) (v : J→ℂ) : ketProbability E v=0 ↔ E.op *ᵥ v=0 := by
  rw [←E.positive.dotProduct_mulVec_zero_iff]
  constructor
  · intro eq
    apply Complex.ext eq
    exact (Complex.nonneg_iff.mp (E.positive.2 v)).2.symm
  · intro eq
    exact congrArg Complex.re eq

/-- A receiver-dependent linear filter that vanishes on every other message
certifies a separate dimension per sender input even if its own hit rate is small. -/
theorem unambiguous_pure (send : X→J→ℂ) (meter : X→Effect J)
    (hit : ∀i,0<ketProbability (meter i) (send i))
    (miss : ∀i j,i≠j → ketProbability (meter i) (send j)=0) : Fintype.card X≤Fintype.card J := by
  classical
  have independent : LinearIndependent ℂ send := by
    apply Fintype.linearIndependent_iff.mpr
    intro c sum i
    let L := Matrix.toLin' (meter i).op
    have kills (j : X) (ne : j≠i) : L (send j)=0 :=
      (zero_action _ _).mp (miss i j ne.symm)
    have alive : L (send i)≠0 := fun dead=>(hit i).ne' ((zero_action _ _).mpr dead)
    have eq := congrArg L sum
    simp only [map_sum,map_smul,map_zero] at eq
    rw [Finset.sum_eq_single i (fun j _ h=>by rw [kills j h,smul_zero]) (by simp)] at eq
    exact (smul_eq_zero.mp eq).resolve_right alive
  simpa using independent.fintype_card_le_finrank

private theorem trace_on_ket (E : Effect J) (v : QuantumSearchRegister.Memory J) :
    (outer v * E.op).trace = star (fun i=>v i) ⬝ᵥ (E.op *ᵥ (fun i=>v i)) := by
  change ∑ i,∑ j,v i*star (v j)*E.op j i=∑ j,star (v j)*(∑ i,E.op j i*v i)
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun i _=>by ring))

private theorem mixed_expansion (E : Effect J) (ρ : Density J) :
    mixedProbability E ρ=∑ j,(spectral ρ).weight j*ketProbability E ((spectral ρ).ket j) := by
  rw [mixedProbability,←spectral_matrix ρ,matrix,Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,trace_on_ket,Complex.re_ofReal_mul]
  rfl

/-- This applies to every positive trace-one preparation, even if two names
use different ranks and no decomposition label is transmitted. -/
theorem unambiguous_mixed (send : X→Density J) (meter : X→Effect J)
    (hit : ∀i,0<mixedProbability (meter i) (send i))
    (miss : ∀i j,i≠j → mixedProbability (meter i) (send j)=0) : Fintype.card X≤Fintype.card J := by
  classical
  choose j properties using fun i=>supported (spectral (send i)) (fun k=>ketProbability (meter i) ((spectral (send i)).ket k))
  let chosen (i : X) := (spectral (send i)).ket (j i)
  apply unambiguous_pure (fun i k=>chosen i k) meter
  · intro i
    exact (hit i).trans_le ((mixed_expansion _ _).trans_le (properties i).2)
  · intro i a ne
    have zero := (mixed_expansion (meter i) (send a)).symm.trans (miss i a ne)
    have pos (k : J) : 0≤ketProbability (meter i) ((spectral (send a)).ket k) := (meter i).positive.re_dotProduct_nonneg _
    have bound := Finset.single_le_sum (f:=fun k=>(spectral (send a)).weight k*ketProbability (meter i) ((spectral (send a)).ket k))
      (fun k _=>mul_nonneg ((spectral (send a)).nonneg k) (pos k)) (Finset.mem_univ (j a))
    rw [zero] at bound
    exact le_antisymm (nonpos_of_mul_nonpos_right bound (properties a).1) (pos _)

/-- A perfect one-way comparison of all n-bit names uses dimension at least 2^n. -/
theorem exact_names (send : Payload n→Density J) (meter : Payload n→Effect J)
    (exactly : ∀ i j,mixedProbability (meter i) (send j)=if i=j then 1 else 0) : 2^n≤Fintype.card J := by
  have need := unambiguous_mixed send meter (fun i=>by rw [exactly,if_pos rfl]; norm_num)
    (fun i j ne=>by rw [exactly,if_neg ne])
  simpa [Payload,Fintype.card_fun] using need

end
end PhysicalPnp.FixedSearchFingerprint
