import PhysicalPnp.WiringProjectiveThetaProjectors
import PhysicalPnp.WiringProjectiveThetaChannel
import PhysicalPnp.WiringContextualRing

/-! Theta-body optimum and ordinary zero-error codebooks for the same compiled
contextual ring with 311,430 reduced data sites. -/

namespace PhysicalPnp.WiringProjective.Theta

open SharingCircle (Order rot)
open WiringSoftGround
open WiringContextual

def sourceGraph (x : Word) := graph (rot (SingleRailSAT.stations x)) (SingleRailSAT.program x)

theorem source_proper (x : Word) :
    Packing.Proper (rot (SingleRailSAT.stations x)) (SingleRailSAT.program x) := by
  intro i
  obtain ⟨a,b,c⟩ := SingleRailSAT.proper x i
  exact ⟨a,c,b⟩

/-- A classical codebook saturates the three-ports-per-station bound exactly
when the original binary input has a satisfying assignment. -/
theorem source_exact (x : Word) :
    3*(sourceGraph x).indepNum=SingleRailSAT.stations x ↔ HistoryCNF.BinarySAT x := by
  change 3*(graph _ _).indepNum=_ ↔ _
  rw [independence_exact _ _ (source_proper x),←SingleRailSAT.file_eq,SingleRailSAT.file_iff]

noncomputable def contextTable : Table (sourceGraph Ring.source) :=
  projectorTable _ _ Ring.values Ring.models.1 Ring.models.2

/-- The real certificate agrees entry by entry with the concrete rational
projector certificate for the contextual input. -/
theorem context_entries (i j : Option (Fin Ring.sites)) :
    contextTable.M i j=(Ring.momentTable.M i j : ℝ) :=
  projector_entry _ _ Ring.values Ring.models.1 Ring.models.2 i j

theorem context_mass : mass contextTable=103810 := by
  have h : 3*mass contextTable=(Ring.sites : ℝ) :=
    projector_mass _ _ Ring.values Ring.models.1 Ring.models.2
  have size : (Ring.sites : ℝ)=311430 := by exact_mod_cast Ring.dimensions
  linarith

theorem context_max :
    IsGreatest (Set.range (mass (G := sourceGraph Ring.source))) (103810 : ℝ) := by
  have exactValue : (Ring.sites : ℝ)/3=103810 := by rw [Ring.dimensions]; norm_num
  rw [←exactValue]
  exact projector_max _ _ (source_proper Ring.source) Ring.values Ring.models.1 Ring.models.2

theorem context_theta : theta (sourceGraph Ring.source)=103810 := context_max.csSup_eq

theorem context_independence : (sourceGraph Ring.source).indepNum≤103809 := by
  have bound : 3*(sourceGraph Ring.source).indepNum≤Ring.sites :=
    independence_bound _ _ (source_proper Ring.source)
  have unequal : 3*(sourceGraph Ring.source).indepNum≠Ring.sites :=
    fun h => Raw.not_sat ((source_exact Ring.source).mp h)
  have count := Ring.dimensions
  omega

/-- Every classical codebook with pairwise disjoint station-output supports is
strictly smaller than the exhibited theta-body mass. -/
theorem context_codebook (S : Finset (Fin Ring.sites))
    (decode : ZeroError (rot Ring.sites) (SingleRailSAT.program Ring.source) S) : S.card≤103809 := by
  apply Nat.le_trans _ context_independence
  exact (largest_codebook _ _ (source_proper Ring.source)).2 ⟨S,decode,rfl⟩

theorem context_gap : (¬HistoryCNF.BinarySAT (SingleRailSAT.file Ring.source)) ∧
    theta (sourceGraph Ring.source)=103810 ∧ (sourceGraph Ring.source).indepNum≤103809 :=
  ⟨Ring.false_file,context_theta,context_independence⟩

end PhysicalPnp.WiringProjective.Theta
