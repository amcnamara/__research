import PhysicalPnp.GridWitnessOrderChannel
import PhysicalPnp.PlanarCapacity
import PhysicalPnp.TourSwitchLaneRandomAccess
import PhysicalPnp.TourSwitchLaneNoisy

/-! Capacity and certainty assumptions for ordered grid queries. The area
inequality is conditional on an accessible-state budget. The finite planar
model supplies one calibration. The noisy classical statement uses a shared
uniform independent seed. A bounded-error quantum protocol gives a random
access code with the same register and one chosen measurement. -/
namespace PhysicalPnp.GridWitnessOrder
open TourSwitchExactRows (ClassicalExact MixedExact)
open TourSwitchLaneDialogue (Mask)
open FixedSearchFingerprint (Effect mixedProbability)
open QuantumSearchMixedAdvice (Density)
open private one_mark reads from PhysicalPnp.GridWitnessOrderChannel
open private complement_mixed from PhysicalPnp.TourSwitchLaneQuantum

private theorem area_of_states {d states : ℕ} (room : 2^d≤states) {surface planck : ℝ}
    (hp : 0<planck) (capacity : Real.log states≤surface/(4*planck)) :
    ((d:ℝ)*Real.log 2)*(4*planck)≤surface := by
  have count : (2:ℝ)^d≤states := by exact_mod_cast room
  have entropy := Real.log_le_log (pow_pos (by norm_num : (0:ℝ)<2) _) count
  rw [Real.log_pow] at entropy
  exact (le_div_iff₀ (by positivity : 0<4*planck)).mp (entropy.trans capacity)

theorem mixed_area (order : Fin (k*k)≃Site k) (H : Type*) [Fintype H] [DecidableEq H]
    (reader : MixedExact (response (midpoint order)) H) {surface planck : ℝ}
    (hp : 0<planck) (cap : Real.log (Fintype.card H)≤surface/(4*planck)) :
    (((k/4:ℕ):ℝ)*Real.log 2)*(4*planck)≤surface :=
  area_of_states (mixed_dimension order H reader) hp cap

theorem planar_area (order : Fin (k*k)≃Site k) (A : Type*) [Fintype A] [DecidableEq A] [Nonempty A]
    (region : Finset AreaSimulation.Point)
    (reader : ClassicalExact (response (midpoint order)) ↥(PlanarCapacity.records A region))
    {planck faceArea : ℝ} (hp : 0<planck) (fit : 2*planck*Real.log (Fintype.card A)≤faceArea) :
    (((k/4:ℕ):ℝ)*Real.log 2)*(4*planck)≤(AreaSimulation.boundary region).card*faceArea := by
  apply area_of_states (classical_message order _ reader) hp
  simpa only [Fintype.card_coe] using PlanarCapacity.area_cap A region hp fit

theorem serial_qubits (order : Fin (k*k)≃Site k) (rate ticks : ℕ)
    (reader : MixedExact (response (midpoint order)) (Fin (rate*ticks)→Bool)) : k/4≤rate*ticks :=
  quantum_bits order _ reader

/-- On a grid of side 12t, a sender and receiver who are right on at least
two thirds of the common seeds for every input still need a growing alphabet. -/
theorem noisy_classical {S Γ : Type*} [Fintype S] [Nonempty S] [Fintype Γ] (t : ℕ)
    (order : Fin ((12*t)*(12*t))≃Site (12*t)) (send : S→Left (midpoint order)→Γ)
    (read : S→Γ→Right (midpoint order)→Bool)
    (reliable : ∀x y,2*Fintype.card S ≤ 3*(Finset.univ.filter
        (fun s=>read s (send s x) y=response (midpoint order) x y)).card) :
    32^t≤Fintype.card Γ*27^t := by
  have eq : 12*t/4=3*t := by omega
  obtain ⟨cross⟩ : Nonempty (Crossing (midpoint order) (3*t)) := eq ▸ balanced _ (midpoint_card order)
  let pack (s : S) (x : Mask (3*t)) := send s (leftInput cross x)
  let query (i : Fin (3*t)) := rightInput cross (fun j=>decide (j=i))
  let answer (s : S) (g : Γ) (i : Fin (3*t)) := !(read s g (query i))
  apply TourSwitchLaneNoisy.alphabet_lower t pack answer
  intro x i
  have test := reliable (leftInput cross x) (query i)
  have flip (a b : Bool) : ((!a)=b) ↔ a=(!b) := by cases a <;> cases b <;> decide
  have seeds : Finset.univ.filter (fun s=>answer s (pack s x) i=x i) =
      Finset.univ.filter (fun s=>read s (send s (leftInput cross x)) (query i) =
        response (midpoint order) (leftInput cross x) (query i)) := by
    ext s
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,answer,pack,query,reads,one_mark]
    exact flip _ _
  change 2*Fintype.card S ≤ 3*(Finset.univ.filter (fun s=>answer s (pack s x) i=x i)).card
  rw [seeds]
  exact test

theorem noisy_quantum (order : Fin (k*k)≃Site k) (H : Type*) [Fintype H] [DecidableEq H]
    (eps : ℝ) (send : Left (midpoint order)→Density H) (read : Right (midpoint order)→Effect H)
    (reliable : ∀x y,let p:=mixedProbability (read y) (send x)
      1-eps ≤ if response (midpoint order) x y then p else 1-p) :
    ∃ (states : Mask (k/4)→Density H) (measure : Fin (k/4)→Effect H),∀ x i,
      let p:=mixedProbability (measure i) (states x)
      1-eps ≤ if x i then p else 1-p := by
  obtain ⟨cross⟩ := balanced _ (midpoint_card order)
  let query (i : Fin (k/4)) := rightInput cross (fun j=>decide (j=i))
  refine ⟨send ∘ leftInput cross,fun i=>TourSwitchLaneQuantum.other (read (query i)),?_⟩
  intro x i
  have test := reliable (leftInput cross x) (query i)
  simp only [query,reads,one_mark] at test
  dsimp only [Function.comp_apply,query]
  rw [complement_mixed]
  cases bit : x i <;> simpa only [bit,Bool.not_false,Bool.not_true,if_true,if_false,Bool.false_eq_true,
    sub_sub_cancel] using test

end PhysicalPnp.GridWitnessOrder
