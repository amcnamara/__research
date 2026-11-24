import PhysicalPnp.HistoryBoundarySuperQuarter
import PhysicalPnp.HistoryBoundaryCodedDevice
import PhysicalPnp.HistoryBoundaryQuarterClasses

/-!
# Binary local devices at one-third port faults

Fix the split of losses and insertions, and fix the actual width 3r before
selecting the device. Every radius-one device with at most two logical
states has a protected physical implementation for each r ≥ 2. Its clock
and the input and witness marks are preserved.
-/

namespace PhysicalPnp.HistoryBoundarySuperQuarter

open HistoryBoundaryOrderedLift (BitOrder)
open HistoryBoundaryCodeCapacity (Cells faceCost)
open HistoryBoundaryFaultTolerant (Protected)
open HistoryBoundaryQuarterClasses (Split)

def Hardware (split : Split) (planck : ℝ) (r : ℕ) (D : LocalDevice) : Prop :=
  ∃ (o : BitOrder D) (d : DecidableEq o.Port) (face : ℝ),
    @Fintype.card o.Port o.finite = 3*r ∧ 0 < face ∧
    AreaSimulation.Budget (@Fintype.card D.State D.finiteState) planck face ∧
    @Protected D o d (split r).val (r-(split r).val)

section
variable {S : Type} (label : S ↪ Fin 2) (split : Split) (r : ℕ) (large : 2 ≤ r)

include large in
private theorem room : 2*((r-(split r).val)+(split r).val+1) ≤ 3*r := by
  have h := (split r).isLt
  omega

/-- The port assignment is executable when the two logical labels are given. -/
def binaryCode : S → Cells (3*r) := blocks (room split r large) ∘ label

theorem binary_distance : HistoryBoundaryCodeNoise.Distance (binaryCode label split r large)
    (r-(split r).val) (split r).val :=
  restrict_distance _ (blocks_distance (room split r large)) label

end

/-- Every time, site, input and witness are covered by the same fixed device. -/
theorem simulate_binary (D : LocalDevice) [DecidableEq D.State] (label : D.State ↪ Fin 2)
    (split : Split) (r : ℕ) (large : 2 ≤ r) {planck : ℝ} (hp : 0 < planck) :
    ∃ E : LocalDevice, Hardware split planck r E ∧ ∀ x w t i,
      E.read (evolve E.tick (Verification.loadPair E x w) t i) =
        D.read (evolve D.tick (Verification.loadPair D x w) t i) := by
  let code := binaryCode label split r large
  have sep : HistoryBoundaryCodeNoise.Distance code (r-(split r).val) (split r).val :=
    binary_distance label split r large
  let E := HistoryBoundaryCodedDevice.device D code sep
  obtain ⟨positive,budget⟩ := HistoryBoundaryCodedDevice.calibration D code sep hp
  refine ⟨E, ⟨HistoryBoundaryCodedDevice.bitOrder D code sep, inferInstanceAs (DecidableEq (Fin (3*r))),
    faceCost planck (max (3*r) 1), HistoryBoundaryCodedDevice.ports D code sep, positive, budget,
    HistoryBoundaryCodedDevice.protection D code sep⟩, ?_⟩
  exact HistoryBoundaryCodedDevice.paired_ideal D code sep

private theorem simulate_small (D : LocalDevice) (small : @Fintype.card D.State D.finiteState ≤ 2)
    (split : Split) (r : ℕ) (large : 2 ≤ r) {planck : ℝ} (hp : 0 < planck) :
    ∃ E : LocalDevice, Hardware split planck r E ∧ ∀ x w t i,
      E.read (evolve E.tick (Verification.loadPair E x w) t i) =
        D.read (evolve D.tick (Verification.loadPair D x w) t i) := by
  classical
  letI := D.finiteState
  obtain ⟨label⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using small : Fintype.card D.State ≤ Fintype.card (Fin 2))
  exact simulate_binary D label split r large hp

def BinaryP (L : Language) : Prop :=
  ∃ (D : LocalDevice) (p : Polynomial ℕ), @Fintype.card D.State D.finiteState ≤ 2 ∧
    ∀ x, D.output x (p.eval x.length) = L x

def BinaryNP (L : Language) : Prop :=
  ∃ (D : LocalDevice) (w t : Polynomial ℕ), @Fintype.card D.State D.finiteState ≤ 2 ∧
    HistoryBoundaryNative.Verifies L D w t

def ThirdP (split : Split) (planck : ℝ) (r : ℕ) (L : Language) : Prop :=
  ∃ (E : LocalDevice) (p : Polynomial ℕ), Hardware split planck r E ∧
    ∀ x, E.output x (p.eval x.length) = L x

def ThirdNP (split : Split) (planck : ℝ) (r : ℕ) (L : Language) : Prop :=
  ∃ (E : LocalDevice) (w t : Polynomial ℕ), Hardware split planck r E ∧
    HistoryBoundaryNative.Verifies L E w t

theorem binaryP_subset (split : Split) (r : ℕ) (large : 2 ≤ r) {planck : ℝ} (hp : 0 < planck)
    {L : Language} (works : BinaryP L) : ThirdP split planck r L := by
  obtain ⟨D,p,small,checks⟩ := works
  obtain ⟨E,hw,same⟩ := simulate_small D small split r large hp
  exact ⟨E,p,hw,fun x => (same x [] (p.eval x.length) 0).trans (checks x)⟩

theorem binaryNP_subset (split : Split) (r : ℕ) (large : 2 ≤ r) {planck : ℝ} (hp : 0 < planck)
    {L : Language} (works : BinaryNP L) : ThirdNP split planck r L := by
  obtain ⟨D,w,t,small,checks⟩ := works
  obtain ⟨E,hw,same⟩ := simulate_small D small split r large hp
  refine ⟨E,w,t,hw,fun x => (checks x).trans ?_⟩
  exact exists_congr fun z => and_congr_right fun _ => by rw [same]

theorem thirdP_inP {split : Split} {planck : ℝ} {r : ℕ} {L : Language}
    (works : ThirdP split planck r L) : InP L := by
  obtain ⟨E,p,_,checks⟩ := works
  exact inLocalP_iff_inP.mp ⟨E,p,checks⟩

theorem thirdNP_inNP {split : Split} {planck : ℝ} {r : ℕ} {L : Language}
    (works : ThirdNP split planck r L) : InNP L := by
  obtain ⟨E,w,t,_,checks⟩ := works
  exact inLocalNP_iff_inNP.mp ⟨E,w,t,checks⟩

end PhysicalPnp.HistoryBoundarySuperQuarter
