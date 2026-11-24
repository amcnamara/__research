import PhysicalPnp.GridWitnessOrderWriter
import PhysicalPnp.TourSwitchExactRows

/-! The induced matching also supplies independently addressable suffix
queries on the actual mask verifier. Sending an exact classical message
or an unassisted mixed quantum register costs bits at every midpoint,
even though one fixed tape writer supplies a witness in linear time. -/
namespace PhysicalPnp.GridWitnessOrder

open TourSwitchExactRows (ClassicalExact MixedExact Table)
open TourSwitchLaneDialogue (Mask apart)

def response (s : Finset (Site k)) (x : Left s) (y : Right s) : Bool :=
  BinarySATVerifier.accepts (file k) (nativeMask (join s x y))

private def compareMarks (x y : Mask d) := decide (apart x y)

private theorem one_mark (x : Mask d) (j : Fin d) :
    compareMarks x (fun i=>decide (i=j))= !(x j) := by
  apply Bool.eq_iff_iff.mpr
  change decide (apart x (fun i=>decide (i=j)))=true ↔ _
  simp only [decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · intro clear
    cases bit : x j with
    | false => rfl
    | true => simpa using clear j bit
  · intro good i selected
    apply decide_eq_false
    rintro rfl
    simp [selected] at good

private def disjointRows (d : ℕ) : Table (compareMarks (d:=d)) (Mask d) where
  name := id
  answer := compareMarks
  onto := Function.surjective_id
  correct := fun _ _=>rfl
  separate := by
    intro x y neq
    obtain ⟨i,h⟩ := Function.ne_iff.mp neq
    refine ⟨fun j=>decide (j=i),?_⟩
    rw [one_mark,one_mark]
    intro eq
    exact h (by simpa using congrArg Bool.not eq)

private theorem reads {s : Finset (Site k)} (cross : Crossing s d) (x y : Mask d) :
    response s (leftInput cross x) (rightInput cross y)=compareMarks x y := by
  apply Bool.eq_iff_iff.mpr
  exact (native_iff _).trans ((induced_iff ..).trans decide_eq_true_iff.symm)

theorem classical_message (order : Fin (k*k) ≃ Site k) (Γ : Type*) [Fintype Γ]
    (exact_ : ClassicalExact (response (midpoint order)) Γ) : 2^(k/4)≤Fintype.card Γ := by
  obtain ⟨cross⟩ := balanced (midpoint order) (midpoint_card order)
  obtain ⟨send,read,correct⟩ := exact_
  have restricted : ClassicalExact (compareMarks (d:=k/4)) Γ :=
    ⟨send ∘ leftInput cross,fun g y=>read g (rightInput cross y),
      fun x y=>(correct _ _).trans (reads cross x y)⟩
  simpa [Mask] using (TourSwitchExactRows.classical_iff (disjointRows (k/4)) Γ).mp restricted

theorem mixed_dimension (order : Fin (k*k) ≃ Site k) (H : Type*) [Fintype H] [DecidableEq H]
    (exact_ : MixedExact (response (midpoint order)) H) : 2^(k/4)≤Fintype.card H := by
  obtain ⟨cross⟩ := balanced (midpoint order) (midpoint_card order)
  obtain ⟨send,read,correct⟩ := exact_
  have restricted : MixedExact (compareMarks (d:=k/4)) H := by
    refine ⟨send ∘ leftInput cross,read ∘ rightInput cross,fun x y=>?_⟩
    simpa only [Function.comp_apply,reads] using correct (leftInput cross x) (rightInput cross y)
  simpa [Mask] using (TourSwitchExactRows.mixed_iff (disjointRows (k/4)) H).mp restricted

theorem quantum_bits (order : Fin (k*k)≃Site k) (q : ℕ)
    (exact_ : MixedExact (response (midpoint order)) (Fin q→Bool)) : k/4≤q := by
  have dim : 2^(k/4)≤2^q := by simpa using mixed_dimension order _ exact_
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp dim

theorem classical_bits (order : Fin (k*k)≃Site k) (q : ℕ)
    (exact_ : ClassicalExact (response (midpoint order)) (Fin q→Bool)) : k/4≤q := by
  have room : 2^(k/4)≤2^q := by simpa using classical_message order _ exact_
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp room

end PhysicalPnp.GridWitnessOrder
