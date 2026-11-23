import PhysicalPnp.IsingTwoTrackVerifier

/-! Measurement tolerances for the two-unit ground-energy decision. The
instrument may minimize the perturbed couplings and add a measurement error. -/

namespace PhysicalPnp.IsingTwoTrackMeasurement

open LocalReferenceSpin (Formula)
open IsingTwoTrackVerifier (source order State floor energy)
open IsingPatchLayout (Bond)

def broken (F : Formula d) (s : State F) (b : Bond (order F)) :=
  IsingSignedPatch.bondCost (IsingListPatch.cableSign (source F)) s b

noncomputable def calibrated (F : Formula d) (g : Bond (order F)→ℝ) (s : State F) :=
  ∑ b,g b*(broken F s b:ℝ)

noncomputable def drift {I : Type*} [Fintype I] (g : I→ℝ) := ∑ b,|g b-1|

private theorem unit_sum_error {I : Type*} [Fintype I] (g : I→ℝ) (c : I→ℕ) (unit : ∀ b,c b≤1) :
    |(∑ b,g b*(c b:ℝ))-((∑ b,c b:ℕ):ℝ)|≤drift g := by
  have identity : (∑ b,g b*(c b:ℝ))-((∑ b,c b:ℕ):ℝ)=∑ b,(g b-1)*(c b:ℝ) := by
    simp only [Nat.cast_sum,sub_mul,one_mul,Finset.sum_sub_distrib]
  rw [identity]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro b _
  rw [abs_mul,abs_of_nonneg (show (0:ℝ)≤(c b:ℝ) from Nat.cast_nonneg _)]
  have bound : (c b:ℝ)≤1 := by exact_mod_cast unit b
  simpa only [mul_one] using mul_le_mul_of_nonneg_left bound (abs_nonneg (g b-1))

theorem energy_error (F : Formula d) (g : Bond (order F)→ℝ) (s : State F) :
    |calibrated F g s-(energy F s:ℝ)|≤drift g :=
  unit_sum_error g (broken F s) (IsingSignedPatch.unit_cost _ s)

theorem read_error (F : Formula d) {h : ℕ} (ground : IsingTwoTrackVerifier.IsMinimum F h)
    (g : Bond (order F)→ℝ) (winner : State F) (slack : ℝ) (slack_nonneg : 0≤slack)
    (near : ∀ s,calibrated F g winner≤calibrated F g s+slack) (reading detector : ℝ)
    (meter : |reading-calibrated F g winner|≤detector) : |reading-(h:ℝ)|≤drift g+detector+slack := by
  obtain ⟨lo,⟨best,attains⟩⟩ := ground
  have physical : (h:ℝ)≤(energy F winner:ℝ) := by exact_mod_cast lo winner
  have below := (abs_le.mp (energy_error F g winner)).1
  have above := (abs_le.mp (energy_error F g best)).2
  rw [attains] at above
  have m := abs_le.mp meter
  exact abs_le.mpr ⟨by linarith only [physical,below,m.1,slack_nonneg],by linarith only [near best,above,m.2]⟩

theorem verifier_decision (V : Machine) (x : Word) (w t : ℕ) (total : Thermal.TotalAt V x w t)
    (g : Bond (order (ParsimoniousCNF.verifierCNF V x w t))→ℝ)
    (winner : State (ParsimoniousCNF.verifierCNF V x w t)) (reading detector slack : ℝ) :
    let F := ParsimoniousCNF.verifierCNF V x w t
    0≤slack → (∀ s,calibrated F g winner≤calibrated F g s+slack) → |reading-calibrated F g winner|≤detector →
    drift g+detector+slack<1 →
    (reading<(floor F:ℝ)+1 ↔ 0<Fintype.card (Thermal.AcceptingCertificates V x w t)) := by
  dsimp only
  intro slack_nonneg near meter precision
  have bound := read_error _ (IsingTwoTrackVerifier.verifier_minimum V x w t total)
    g winner slack slack_nonneg near reading detector meter
  split_ifs at bound with yes
  · exact ⟨fun _ => yes,fun _ => by linarith only [(abs_le.mp bound).2,precision]⟩
  · push_cast at bound
    exact ⟨fun h => False.elim (by linarith only [(abs_le.mp bound).1,precision,h]),fun h => False.elim (yes h)⟩

/-- A quarter-unit search error and a quarter-unit detector error may both
be present under an inverse-polynomial per-bond calibration error. -/
theorem per_bond_budget (F : Formula d) (g : Bond (order F)→ℝ)
    (cap : ∀ b,|g b-1|≤1/(2*((Fintype.card (Bond (order F)):ℝ)+1))) :
    drift g+1/4+1/4<1 := by
  have sum := Finset.sum_le_sum (s:=Finset.univ) (fun b _ => cap b)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at sum
  change drift g≤_ at sum
  have pos : 0<2*((Fintype.card (Bond (order F)):ℝ)+1) := by positivity
  have bound : (Fintype.card (Bond (order F)):ℝ)*(1/(2*((Fintype.card (Bond (order F)):ℝ)+1)))<1/2 := by
    rw [← mul_div_assoc, mul_one, div_lt_iff₀ pos]; linarith
  linarith

end PhysicalPnp.IsingTwoTrackMeasurement
