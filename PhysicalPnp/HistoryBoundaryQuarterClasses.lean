import PhysicalPnp.HistoryBoundaryQuarterCode
import PhysicalPnp.HistoryBoundaryCodedDevice
import Mathlib.Data.Nat.Log

/-! A single fractional noise law at every physical width. For a bank of
4r ports the losses and insertions at each update sum to a budget of r.
The allocation between the two directions is specified before the device
is chosen. Both ordinary complexity classes survive even at this fraction. -/
namespace PhysicalPnp.HistoryBoundaryQuarterClasses

open HistoryBoundaryOrderedLift (BitOrder)
open HistoryBoundaryFaultTolerant (Protected)
open private calibration from PhysicalPnp.AreaSimulation

/-- A split supplies the maximum losses as a function of the total error
budget. The remainder is the maximum allowed number of spurious ports. -/
abbrev Split := (r : ℕ) → Fin (r+1)

/-- A cell represents all k-bit words with one universal code. At width
4r it must tolerate the prescribed split of r physical port faults. -/
def Room (split : Split) (k : ℕ) (planck face : ℝ) : Prop :=
  ∃ (r : ℕ) (code : HistoryBoundaryQuarterCode.Bits k → HistoryBoundaryCodeCapacity.Cells (4*r)),
    HistoryBoundaryCodeNoise.Universal code (r-(split r).val) (split r).val ∧
    AreaSimulation.Budget (2^(4*r)) planck face

theorem room_iff (split : Split) (k : ℕ) {planck face : ℝ} (hp : 0<planck) :
    Room split k planck face ↔
      HistoryBoundaryCodeCapacity.faceCost planck (HistoryBoundaryQuarterCode.width k) ≤ face := by
  have total (r : ℕ) : r-(split r).val+(split r).val = r :=
    Nat.sub_add_cancel (Nat.le_of_lt_succ (split r).isLt)
  constructor
  · rintro ⟨r,code,good,budget⟩
    have least := HistoryBoundaryQuarterCode.least_width code good (by rw [total])
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr least)
      (Real.log_nonneg (by norm_num))) hp.le).trans
      ((HistoryBoundaryCodeCapacity.port_budget _ hp).mp budget)
  · intro area
    let r := 2^k-1
    exact ⟨r,HistoryBoundaryQuarterCode.code,HistoryBoundaryQuarterCode.universal k (total r).le,
      (HistoryBoundaryCodeCapacity.port_budget _ hp).mpr area⟩

def Hardware (split : Split) (planck : ℝ) (D : LocalDevice) : Prop :=
  ∃ (o : BitOrder D) (dec : DecidableEq o.Port) (r : ℕ) (a : ℝ),
    0<r ∧ @Fintype.card o.Port o.finite = 4*r ∧ 0<a ∧
    AreaSimulation.Budget (@Fintype.card D.State D.finiteState) planck a ∧
    @Protected D o dec (split r).val (r-(split r).val)

def QuarterP (split : Split) (planck : ℝ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (p : Polynomial ℕ), Hardware split planck D ∧
    ∀ x, D.output x (p.eval x.length) = L x

def QuarterNP (split : Split) (planck : ℝ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (w p : Polynomial ℕ), Hardware split planck D ∧
    HistoryBoundaryNative.Verifies L D w p

private theorem simulate (split : Split) {planck : ℝ} (hp : 0<planck) (D : LocalDevice) :
    ∃ E : LocalDevice, Hardware split planck E ∧
      ∀ x w t i, E.read (evolve E.tick (Verification.loadPair E x w) t i) =
        D.read (evolve D.tick (Verification.loadPair D x w) t i) := by
  classical
  letI := D.finiteState
  let q := Fintype.card D.State
  let k := Nat.clog 2 (max 4 q)
  let r := 2^k-1
  let s := (split r).val
  let e := r - s
  have total : e+s=r := Nat.sub_add_cancel (Nat.le_of_lt_succ (split r).isLt)
  have fits : q ≤ 2^k := (le_max_right 4 q).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have nontrivial : 4 ≤ 2^k := (le_max_left 4 q).trans (Nat.le_pow_clog Nat.one_lt_two _)
  have positive : 0 < r := by
    dsimp only [r]
    omega
  obtain ⟨code, cert⟩ := (HistoryBoundaryQuarterCode.capacity_iff D.State k e s total).mpr fits
  have margin := (HistoryBoundaryCodeNoise.universal_iff code e s).mp cert
  let E := HistoryBoundaryCodedDevice.device D code margin
  obtain ⟨a,pos,cap⟩ := calibration E hp
  refine ⟨E, ⟨HistoryBoundaryCodedDevice.bitOrder D code margin,
    inferInstanceAs (DecidableEq (Fin (HistoryBoundaryQuarterCode.width k))),
    r,a,positive,?_,pos,cap,?_⟩, ?_⟩
  · exact HistoryBoundaryCodedDevice.ports D code margin
  · exact HistoryBoundaryCodedDevice.protection D code margin
  · exact HistoryBoundaryCodedDevice.paired_ideal D code margin

theorem quarterP_iff (split : Split) {planck : ℝ} (hp : 0<planck) (L : Language) :
    QuarterP split planck L ↔ InP L := by
  rw [← inLocalP_iff_inP]
  constructor
  · rintro ⟨D,p,_,runs⟩
    exact ⟨D,p,runs⟩
  · rintro ⟨D,p,runs⟩
    obtain ⟨E,physical,same⟩ := simulate split hp D
    exact ⟨E,p,physical,fun x => (same x [] (p.eval x.length) 0).trans (runs x)⟩

theorem quarterNP_iff (split : Split) {planck : ℝ} (hp : 0<planck) (L : Language) :
    QuarterNP split planck L ↔ InNP L := by
  rw [← inLocalNP_iff_inNP]
  constructor
  · rintro ⟨D,w,p,_,checks⟩
    exact ⟨D,w,p,checks⟩
  · rintro ⟨D,w,p,checks⟩
    obtain ⟨E,physical,same⟩ := simulate split hp D
    refine ⟨E,w,p,physical,fun x => (checks x).trans ?_⟩
    exact exists_congr fun z => and_congr_right fun _ => by rw [same]

theorem raw_sat (split : Split) {planck : ℝ} (hp : 0<planck) :
    QuarterNP split planck HistoryCNF.binarySATLanguage ∧
    (QuarterP split planck HistoryCNF.binarySATLanguage ↔ PEqualsNP) :=
  ⟨(quarterNP_iff split hp _).mpr BinarySATMembership.inNP,
    (quarterP_iff split hp _).trans HistoryWriter.Reduction.raw_sat_iff⟩

/-- Here the direction of each faulty physical bit is unrestricted. -/
def flips {D : LocalDevice} (o : BitOrder D) [DecidableEq o.Port] (r : ℕ)
    (u v : D.State) : Prop :=
  (o.encode u \ o.encode v).card + (o.encode v \ o.encode u).card ≤ r

/-- A uniform compiler also tolerates one eighth of all stored port bits
flipping in arbitrary directions at every place and tick. The integer
part is taken separately for the fixed bank used by each device. -/
theorem eighth_simulates {planck : ℝ} (hp : 0<planck) (D : LocalDevice) :
    ∃ (E : LocalDevice) (o : BitOrder E) (dec : DecidableEq o.Port) (a : ℝ),
      0<a ∧ AreaSimulation.Budget (@Fintype.card E.State E.finiteState) planck a ∧
      ∀ (x w : Word) (states : ℕ → ℤ → E.State),
        HistoryBoundaryFaultTolerant.Trace (@flips E o dec (@Fintype.card o.Port o.finite/8))
          E.tick (Verification.loadPair E x w) states →
        ∀ t i, E.read (states t i) = D.read (evolve D.tick (Verification.loadPair D x w) t i) := by
  let half : Split := fun r => ⟨r/2, by omega⟩
  obtain ⟨E,⟨o,dec,r,a,_,width,positive,area,protectedRun⟩,same⟩ := simulate half hp D
  letI := dec
  refine ⟨E,o,dec,a,positive,area,?_⟩
  intro x w states history t i
  apply Eq.trans _ (same x w t i)
  apply protectedRun x w states _ t i
  apply history.weaken
  intro u v fault
  unfold flips at fault
  rw [width] at fault
  change (o.encode u \ o.encode v).card ≤ r/2 ∧ (o.encode v \ o.encode u).card ≤ r-r/2
  exact ⟨by omega,by omega⟩

end PhysicalPnp.HistoryBoundaryQuarterClasses
