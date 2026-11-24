import PhysicalPnp.HistoryBoundaryOrderedClasses
import PhysicalPnp.AreaSimulation

/-! Impose an area entropy budget on every finite region of the
three-dimensional grid, together with monotone Boolean bulk gates,
finite cells, and one nearest-neighbor update per tick. -/
namespace PhysicalPnp.HistoryBoundaryOrderedLift

open AreaSimulation (Budget observe observation)
open private calibration from PhysicalPnp.AreaSimulation

/-- Sharp face area for this straight physical embedding when all port
configurations are admissible independent records. Planck denotes an area. -/
theorem port_area (D : LocalDevice) (o : BitOrder D) {planck face : ℝ} (hp : 0<planck) :
    Budget (@Fintype.card D.State D.finiteState) planck face ↔
      planck * ((@Fintype.card o.Port o.finite : ℕ) * Real.log 2) ≤ face := by
  letI := D.finiteState
  letI := o.finite
  letI : Nonempty D.State := ⟨D.load false .blank⟩
  rw [AreaSimulation.budget_iff Fintype.card_pos hp,Fintype.card_congr o.encode,Fintype.card_finset,
    Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]

def AreaP (planck : ℝ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (_ : BitOrder D) (p : Polynomial ℕ) (face : ℝ), 0<face ∧
    Budget (@Fintype.card D.State D.finiteState) planck face ∧
    ∀ x : Word, AreaSimulation.observe D (D.start x) (p.eval x.length) = L x

def AreaNP (planck : ℝ) (L : Language) : Prop :=
  ∃ (D : LocalDevice) (_ : BitOrder D) (s p : Polynomial ℕ) (face : ℝ), 0<face ∧
    Budget (@Fintype.card D.State D.finiteState) planck face ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length≤s.eval x.length ∧
      AreaSimulation.observe D (Verification.loadPair D x w) (p.eval x.length) = true

theorem areaP_iff (L : Language) {planck : ℝ} (hp : 0<planck) : AreaP planck L ↔ InP L := by
  rw [←orderedP_iff]
  constructor
  · rintro ⟨D,o,p,_,_,_,runs⟩
    exact ⟨D,o,p,fun x => (observation ..).symm.trans (runs x)⟩
  · rintro ⟨D,o,p,runs⟩
    obtain ⟨face,pos,cap⟩ := calibration D hp
    exact ⟨D,o,p,face,pos,cap,fun x => (observation ..).trans (runs x)⟩

theorem areaNP_iff (L : Language) {planck : ℝ} (hp : 0<planck) : AreaNP planck L ↔ InNP L := by
  rw [←orderedNP_iff]
  constructor
  · rintro ⟨D,o,s,p,_,_,_,checks⟩
    exact ⟨D,o,s,p,fun x => by simpa only [observation] using checks x⟩
  · rintro ⟨D,o,s,p,checks⟩
    obtain ⟨face,pos,cap⟩ := calibration D hp
    exact ⟨D,o,s,p,face,pos,cap,fun x => by simpa only [observation] using checks x⟩

theorem area_equality {planck : ℝ} (hp : 0<planck) :
    PEqualsNP ↔ ∀ L : Language, AreaP planck L ↔ AreaNP planck L := by
  simp only [PEqualsNP,areaP_iff _ hp,areaNP_iff _ hp]

end PhysicalPnp.HistoryBoundaryOrderedLift
