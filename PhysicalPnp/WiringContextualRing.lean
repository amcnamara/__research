import PhysicalPnp.WiringContextualCensus
import PhysicalPnp.WiringProjectiveMoments
import PhysicalPnp.SingleRailSpinDecision

/-! A false instance in the image of the ordinary compiler has a positive
semidefinite Boolean moment table satisfying every ring equation. It also
gives valid two-wire probability tables and the satisfying energy level. -/
namespace PhysicalPnp.WiringContextual.Ring
open WiringProjective
open WiringProjective.Moments
open SharingCircle (rot Order)
open WiringNinePhase (Affine)

abbrev source := Raw.word
abbrev sites := SingleRailSAT.stations source
abbrev board := WiringSATTriples.board source
def values := solution board Raw.rawProjector

theorem models : (∀i,IsProjection (values i)) ∧ Affine Mat (rot sites) (SingleRailSAT.program source) values :=
  ring_model board Raw.rawProjector Raw.raw_model

def momentTable : Witness (rot sites) (SingleRailSAT.program source) :=
  of_projectors _ _ values models.1 models.2

theorem false_file : ¬HistoryCNF.BinarySAT (SingleRailSAT.file source) :=
  fun h => Raw.not_sat ((SingleRailSAT.file_iff source).mp h)

theorem dimensions : sites=311430 := by
  change (30*(WiringSATTriples.board Raw.word).length)*7=311430
  rw [Raw.census.2.2.2.2.1]

theorem raw_projections : ∃ (x : ℕ→Mat) (G : Std.Sat.CNF ℕ),
    HistoryCNF.parse (SingleRailSAT.file source)=some G ∧ WiringNinePhase.Raw.Sums G x ∧ ∀i,IsProjection (x i) :=
  physical_file _ _ Raw.raw_model

end PhysicalPnp.WiringContextual.Ring

namespace PhysicalPnp.WiringProjective.Moments
open SharingCircle (Order)
variable {e p : Order n}

def rowLinear (W : Witness e p) (i : Fin n) (k : Option (Fin n)) : ℚ :=
  W.M k (some i)+W.M k (some (e i))+W.M k (some (p i))-W.M k none

def rowSquare (W : Witness e p) (i : Fin n) : ℚ :=
  rowLinear W i (some i)+rowLinear W i (some (e i))+rowLinear W i (some (p i))-rowLinear W i none

def energy (W : Witness e p) : ℚ := ∑i,(W.M (some i) (some i)+rowSquare W i)

theorem rowLinear_zero (W : Witness e p) (i) (k) : rowLinear W i k=0 := by
  rw [rowLinear,W.row,sub_self]

theorem rowSquare_zero (W : Witness e p) (i) : rowSquare W i=0 := by simp [rowSquare,rowLinear_zero]

theorem energy_level (W : Witness e p) : 3*energy W=(n:ℚ) := by
  have s : (∑i,(W.M none (some i)+W.M none (some (e i))+W.M none (some (p i)))) =
      ∑ _i : Fin n,(1:ℚ) :=
    Finset.sum_congr rfl (fun i _ => (W.row i none).trans W.norm)
  have he := Equiv.sum_comp e (fun i=>W.M none (some i))
  have hp := Equiv.sum_comp p (fun i=>W.M none (some i))
  simp only [Finset.sum_add_distrib,Equiv.sum_comp,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_one] at s
  simp only [energy,rowSquare_zero,add_zero,W.diagonal]
  linarith

end PhysicalPnp.WiringProjective.Moments

namespace PhysicalPnp.WiringContextual.Ring
open WiringProjective.Moments

theorem gap : (¬HistoryCNF.BinarySAT (SingleRailSAT.file source)) ∧
    3*energy momentTable=(sites:ℚ) ∧ (sites:ℤ)+6≤3*SingleRailSAT.Spin.minimum source :=
  ⟨false_file,energy_level _,(SingleRailSAT.Spin.gap source).2 Raw.not_sat⟩

end PhysicalPnp.WiringContextual.Ring
