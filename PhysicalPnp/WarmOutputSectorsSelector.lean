import PhysicalPnp.WarmOutputSectors
import PhysicalPnp.UniformBoundaryReadout
import PhysicalPnp.WarmGaugeCycles

/-! The physical output is the activity selector relative to the public gauge.
Each is an odd boundary vote on a separate square patch. The sign-independent
patch distribution gives both output sectors exactly the same mass. -/

namespace PhysicalPnp.WarmOutputSectors

open LocalReferenceSpin (Formula)
open IsingPatchNetwork (Patches Cable)
open IsingPatchLayout (fieldEquiv)
open IsingTwoTrackVerifier (State order energy)
open IsingPinnedFeasibility (gauge selector patchId relative)
open WarmPatchObservations (mass blind)
open WarmPatchElimination (baseWeight z)

set_option synthInstance.maxSize 2048

def decision (F : Formula d) (a : Patches (order F)) : Bool :=
  IsingGaugeGrid.flipBit (IsingSignedPatch.majority (a (patchId F gauge)))
    (IsingSignedPatch.majority (a (patchId F selector)))

def condition (F : Formula d) (bit : Bool) (a : Patches (order F)) : ℚ :=
  if decision F a = bit then 1 else 0

def signs (F : Formula d) := IsingListPatch.cableSign (IsingTwoTrackVerifier.source F)
def outputRatio (F : Formula d) := ratio (signs F) (condition F true) (condition F false)

private theorem stored (N : ℕ) (x : IsingPatchLayout.State N) :
    ((fieldEquiv N).symm x).1 = fun i r c => x (.inl (i,r,c)) := rfl

theorem actual (F : Formula d) (x : State F) :
    decision F (((fieldEquiv (order F)).symm x).1) = relative F x selector := by
  simp only [decision,relative,IsingPinnedFeasibility.vote,IsingImprovement.decodeGauge,IsingListPatch.rounded,
    IsingListPatch.restrict,IsingSignedPatch.rounded,patchId,Function.comp_apply,stored]

theorem microscopic (F : Formula d) (b : Bool) :
    mass (signs F) (condition F b) = ∑ x : State F,if relative F x selector=b then z^energy F x else 0 := by
  rw [WarmPatchObservations.microscopic_mass]
  apply Finset.sum_congr rfl
  intro x _
  simp only [condition,actual,ite_mul,one_mul,zero_mul]
  rfl

private theorem distinct_ports (F : Formula d) : patchId F gauge ≠ patchId F selector :=
  fun h => Bool.false_ne_true (Sum.inl.inj ((UniformBoundaryReadout.patches_injective F) h))

private theorem complement (F : Formula d) (a : Patches (order F)) :
    IsingSignedPatch.majority (fun r c => !(a (patchId F selector) r c)) =
      !(IsingSignedPatch.majority (a (patchId F selector))) :=
  by
  have h := IsingPinnedClamps.reverse_vote F (fieldEquiv (order F) (a,fun _ _ => false)) selector
  simpa only [IsingPinnedFeasibility.vote,IsingImprovement.decodeGauge,IsingListPatch.rounded,
    IsingListPatch.restrict,IsingSignedPatch.rounded,patchId,Function.comp_apply,fieldEquiv,Equiv.coe_fn_mk,
    SpinFlip.flip] using h

theorem swap (F : Formula d) (a : Patches (order F)) :
    decision F (WarmGaugeCycles.flip (patchId F selector) a) = !(decision F a) := by
  simp only [decision,WarmGaugeCycles.flip,Equiv.coe_fn_mk,if_neg (distinct_ports F),if_true,complement]
  cases IsingSignedPatch.majority (a (patchId F gauge)) <;> cases IsingSignedPatch.majority (a (patchId F selector)) <;> rfl

theorem condition_support (F : Formula d) (bit : Bool) : Supported (condition F bit) := by
  refine ⟨fun a => by unfold condition; split <;> norm_num,?_⟩
  let a : Patches (order F) := fun _ _ _ => false
  by_cases equal : decision F a=bit
  · exact ⟨a,by simp [condition,equal]⟩
  · refine ⟨WarmGaugeCycles.flip (patchId F selector) a,?_⟩
    have h : (!(decision F a))=bit := by cases a' : decision F a <;> cases bit <;> simp_all
    simpa only [condition,swap,if_pos h] using (by norm_num : (0:ℚ)<1)

theorem fair_sectors (F : Formula d) : blind (condition F true) = blind (condition F false) := by
  change (∑ a, condition F true a * baseWeight a) = _
  rw [← (WarmGaugeCycles.flip (patchId F selector)).sum_comp (fun a => condition F true a * baseWeight a)]
  simp only [blind,condition,swap,WarmGaugeCycles.base_invariant,Bool.not_eq_true']

theorem common_ratio (F : Formula d) : referenceRatio (condition F true) (condition F false) = 1 := by
  rw [referenceRatio,fair_sectors]
  exact div_self (WarmPatchObservations.blind_pos _ (condition_support F false).1 (condition_support F false).2).ne'

theorem order_pos (F : Formula d) : 0<order F := (patchId F gauge).isLt.trans_le' (Nat.zero_le _)

theorem unit_band (F : Formula d) :
    outputRatio F ≤ (radius (order F))^2 ∧ 1 ≤ (radius (order F))^2*outputRatio F := by
  simpa only [common_ratio,mul_one,outputRatio] using against_reference (signs F) (order_pos F)
    (condition F true) (condition F false) (condition_support F true) (condition_support F false)

theorem positive_output (F : Formula d) : 0 < outputRatio F :=
  ratio_pos _ _ _ (condition_support F true) (condition_support F false)

/-- This comparison also applies when the two positive layout orders differ. -/
theorem matched (F : Formula d) (G : Formula k) (lower : ℕ) (hF : lower≤order F) (hG : lower≤order G) :
    outputRatio F ≤ (radius lower)^4*outputRatio G ∧ outputRatio G ≤ (radius lower)^4*outputRatio F := by
  have band {u : ℕ} (h : lower≤u) : (radius u)^2 ≤ (radius lower)^2 := by
    apply pow_le_pow_left₀ (radius_pos _).le
    exact add_le_add_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) _
  have side {j l : ℕ} (U : Formula j) (V : Formula l) (hu : lower≤order U) (hv : lower≤order V) :
      outputRatio U ≤ (radius lower)^4*outputRatio V := by
    have lo := (unit_band V).2.trans (mul_le_mul_of_nonneg_right (band hv) (positive_output V).le)
    have hi := (unit_band U).1.trans (band hu)
    calc
      outputRatio U ≤ (radius lower)^2*1 := by simpa only [mul_one] using hi
      _ ≤ (radius lower)^2*((radius lower)^2*outputRatio V) := mul_le_mul_of_nonneg_left lo (sq_nonneg _)
      _ = _ := by ring
  exact ⟨side F G hF hG,side G F hG hF⟩

theorem standby (F : Formula d) : relative F (IsingImprovement.reference F) selector=false := by
  let q := IsingImprovement.inactive F
  have h := ((IsingGaugeGrid.groundAtEquiv F (IsingGaugeGrid.referenceSite F) false false) q).property.2.1
  simpa only [relative,IsingPinnedFeasibility.vote,IsingImprovement.reference,IsingImprovement.decode_pack,
    IsingPinnedFeasibility.vertex,IsingPinnedFeasibility.gauge,IsingPinnedFeasibility.selector,IsingGaugeGrid.relativeRead,IsingGaugeGrid.relative,
    IsingGaugeGrid.decoded,IsingGaugeGrid.data,IsingGaugeGrid.gauge,q] using h

theorem improving_accept_iff (F : Formula d) :
    (∃ x : State F,relative F x selector=true ∧ energy F x < energy F (IsingImprovement.reference F)) ↔
      Nonempty (ParsimoniousCNF.Models F) := by
  constructor
  · rintro ⟨x,_,better⟩
    exact ⟨IsingImprovement.modelOfImprovement F x better⟩
  · rintro ⟨m⟩
    have h := IsingImprovement.model_better F m
    exact ⟨_,IsingPinnedFeasibility.active F _ h,h⟩

end PhysicalPnp.WarmOutputSectors
