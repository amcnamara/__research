import PhysicalPnp.FoldedPulseTrial
import PhysicalPnp.FoldedPulseKinetic
import PhysicalPnp.UnitIntervalTrialSeedResponse

/-! Individual modes used for the negative trial subspace. Disjointness of
the packed intervals applies both to the wave amplitudes and to their
ordinary derivatives on the entire real line. -/
namespace PhysicalPnp.FoldedSAT.Pulse.ChamberSpan

open Set
open RobustWitness (Formula)
open UnitIntervalKinetic (energy)
noncomputable section

abbrev Model (F : Formula n) := {s : Fin n→Bool // F.eval s=true}

def packet (s : Fin n→Bool) := Focus.localize s UnitIntervalTrialSeed.amplitude

private def seed : IntervalVariationalEnergy.State :=
  ⟨UnitIntervalTrialSeed.amplitude,UnitIntervalTrialSeed.smooth,UnitIntervalTrialSeed.unit⟩

private theorem centered : Focus.Centered seed.amplitude :=
  fun _ h=>Ioo_subset_Icc_self (UnitIntervalTrialSeed.support h)

theorem packet_smooth (s : Fin n→Bool) : ContDiff ℝ 1 (packet s) :=
  Focus.local_smooth s UnitIntervalTrialSeed.smooth

theorem packet_unit (s : Fin n→Bool) : (∫x in (0:ℝ)..1,‖packet s x‖^2)=1 :=
  (Focus.chamberState s seed centered).normalized

theorem packet_energy (s : Fin n→Bool) : energy (deriv (packet s))=48*16^n := by
  have each:=Focus.local_energy s UnitIntervalTrialSeed.smooth (Focus.deriv_vanish centered)
  rw [UnitIntervalTrialSeed.kinetic,mul_comm] at each
  exact each

theorem packet_coupling (F : Formula n) (s : Model F) : Pulse.coupling F (packet s.val)=449/512 := by
  have resp:=Focus.chamber_response F s.val seed centered
  rw [s.property,if_pos rfl] at resp
  exact resp.trans UnitIntervalTrialSeed.response

private theorem same_coord {s t : Fin n→Bool} {x : ℝ}
    (hs : Focus.coordinate n s x∈Icc (0:ℝ) 1) (ht : Focus.coordinate n t x∈Icc (0:ℝ) 1) : s=t :=
  FoldedSAT.disjoint (Subtype.ext ((Focus.pack_forward s x hs).trans (Focus.pack_forward t x ht).symm))

private theorem inside_of_center {u : ℝ} (h : u∈Icc (1/4:ℝ) (3/4)) : u∈Icc (0:ℝ) 1 := by
  obtain ⟨lo,hi⟩:=h;constructor <;> linarith

private theorem packet_inside (s : Fin n→Bool) {x : ℝ} (live : packet s x≠0) : Focus.coordinate n s x∈Icc (0:ℝ) 1 := by
  apply inside_of_center
  apply centered
  exact fun off=>live (by simp [packet,Focus.localize,seed] at off ⊢;simp [off])

private theorem derivative_inside (s : Fin n→Bool) {x : ℝ} (live : deriv (packet s) x≠0) :
    Focus.coordinate n s x∈Icc (0:ℝ) 1 := by
  have active : deriv UnitIntervalTrialSeed.amplitude (Focus.coordinate n s x)≠0 := by
    intro off;apply live;simp [packet,Focus.local_deriv s UnitIntervalTrialSeed.smooth x,off]
  exact inside_of_center (UnitIntervalTrialSeed.closed_support (support_deriv_subset active))

theorem packet_unique {s t : Fin n→Bool} {x : ℝ} (hs : packet s x≠0) (ht : packet t x≠0) : s=t :=
  same_coord (packet_inside s hs) (packet_inside t ht)

theorem derivative_unique {s t : Fin n→Bool} {x : ℝ} (hs : deriv (packet s) x≠0) (ht : deriv (packet t) x≠0) : s=t :=
  same_coord (derivative_inside s hs) (derivative_inside t ht)

end
end PhysicalPnp.FoldedSAT.Pulse.ChamberSpan
