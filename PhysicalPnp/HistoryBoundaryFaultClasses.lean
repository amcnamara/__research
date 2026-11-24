import PhysicalPnp.HistoryBoundaryFaultTolerant
import PhysicalPnp.HistoryBoundaryOrderedArea
import PhysicalPnp.ReversibleLineRawSAT

/-! Radius-one increasing devices on the area-capped line with bounded
port faults at loading and after every refresh. A fixed apparatus must
protect its verdict at every site and time on every legal input pair.
Faults at different positions and times may be chosen together. -/
namespace PhysicalPnp.HistoryBoundaryFaultTolerant

open HistoryBoundaryOrderedLift (BitOrder)
open private calibration from PhysicalPnp.AreaSimulation

def damaged {D : LocalDevice} (o : BitOrder D) [DecidableEq o.Port] (s e : ℕ)
    (before after : D.State) : Prop :=
  Faults s e (o.encode before) (o.encode after)

def Protected (D : LocalDevice) (o : BitOrder D) [DecidableEq o.Port] (s e : ℕ) : Prop :=
  ∀ (x w : Word) (states : ℕ → ℤ → D.State),
    Trace (damaged o s e) D.tick (Verification.loadPair D x w) states →
    ∀ t i, D.read (states t i) = D.read (evolve D.tick (Verification.loadPair D x w) t i)

/-- One bank of independent binary ports, one cell size for all lengths,
one increasing local table and reliable readout on all damaged traces. -/
def Physical (D : LocalDevice) (planck : ℝ) (s e : ℕ) : Prop :=
  ∃ (o : BitOrder D) (d : DecidableEq o.Port) (a : ℝ), 0 < a ∧
    AreaSimulation.Budget (@Fintype.card D.State D.finiteState) planck a ∧
    @Protected D o d s e

def RobustP (planck : ℝ) (s e : ℕ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (p : Polynomial ℕ), Physical D planck s e ∧
    ∀ x, D.output x (p.eval x.length) = L x

def RobustNP (planck : ℝ) (s e : ℕ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (w p : Polynomial ℕ), Physical D planck s e ∧
    HistoryBoundaryNative.Verifies L D w p

private theorem noiseless (D : LocalDevice) [DecidableEq D.State] (s e : ℕ) (x w : Word)
    (t : ℕ) (i : ℤ) :
    (device D s e).read (evolve (device D s e).tick (Verification.loadPair (device D s e) x w) t i) =
      D.read (evolve D.tick (Verification.loadPair D x w) t i) := by
  apply paired_verdict
  exact clean_trace _ (faults_refl s e) _ _

theorem physical_device (D : LocalDevice) [DecidableEq D.State] (s e : ℕ)
    {planck : ℝ} (hp : 0 < planck) : Physical (device D s e) planck s e := by
  obtain ⟨a,pos,cap⟩ := calibration (device D s e) hp
  refine ⟨bitOrder D s e, inferInstanceAs (DecidableEq (D.State × Fin (s+e+1))),
    a, pos, cap, ?_⟩
  intro x w states history t i
  exact (paired_verdict D s e x w states history t i).trans (noiseless D s e x w t i).symm

theorem robustP_iff (L : Language) (s e : ℕ) {planck : ℝ} (hp : 0 < planck) :
    RobustP planck s e L ↔ InP L := by
  rw [← inLocalP_iff_inP]
  constructor
  · rintro ⟨D,p,_,checks⟩
    exact ⟨D,p,checks⟩
  · rintro ⟨D,p,checks⟩
    classical
    exact ⟨device D s e,p,physical_device D s e hp,fun x =>
      (noiseless D s e x [] (p.eval x.length) 0).trans (checks x)⟩

theorem robustNP_iff (L : Language) (s e : ℕ) {planck : ℝ} (hp : 0 < planck) :
    RobustNP planck s e L ↔ InNP L := by
  rw [← inLocalNP_iff_inNP]
  constructor
  · rintro ⟨D,w,p,_,checks⟩
    exact ⟨D,w,p,checks⟩
  · rintro ⟨D,w,p,checks⟩
    classical
    refine ⟨device D s e,w,p,physical_device D s e hp,fun x => (checks x).trans ?_⟩
    exact exists_congr fun z => and_congr_right fun _ => by rw [noiseless]

/-- The same raw binary SAT decision target tests ordinary equality when
the physical reader must tolerate fixed losses and insertions forever. -/
theorem robust_raw_sat_iff (s e : ℕ) {planck : ℝ} (hp : 0 < planck) :
    RobustP planck s e HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (robustP_iff _ s e hp).trans HistoryWriter.Reduction.raw_sat_iff

theorem robust_raw_verifier (s e : ℕ) {planck : ℝ} (hp : 0 < planck) :
    RobustNP planck s e HistoryCNF.binarySATLanguage :=
  (robustNP_iff _ s e hp).mpr BinarySATMembership.inNP

/-- Every protected reader fails on arbitrarily long well-formed files
exactly when ordinary P and NP are distinct. Protection makes all allowed
damaged histories on such a file return the same incorrect bit. -/
theorem long_failure_iff (s e : ℕ) {planck : ℝ} (hp : 0 < planck) :
    ¬PEqualsNP ↔ ∀ (D : LocalDevice) (p : Polynomial ℕ), Physical D planck s e →
      ∀ B : ℕ, ∃ x : Word, B < x.length ∧ (HistoryCNF.parse x).isSome ∧
        D.output x (p.eval x.length) ≠ HistoryCNF.binarySATLanguage x := by
  constructor
  · intro neq D p _ B
    let L : Language := fun x => D.output x (p.eval x.length)
    have machine : InP L := inLocalP_iff_inP.mp ⟨D,p,fun _ => rfl⟩
    obtain ⟨C,same⟩ := (ReversibleLine.Uniform.recognizes_iff_exact L).mp
      ((ReversibleLine.Uniform.inP_iff L).mp machine)
    obtain ⟨x,long,valid,miss⟩ := ReversibleLine.Uniform.unbounded_failure_iff.mp neq C B
    exact ⟨x,long,valid,fun correct => miss ((same x).trans correct)⟩
  · intro failures equal
    obtain ⟨D,p,physical,correct⟩ := (robust_raw_sat_iff s e hp).mpr equal
    obtain ⟨x,_,_,miss⟩ := failures D p physical 0
    exact miss (correct x)

end PhysicalPnp.HistoryBoundaryFaultTolerant
