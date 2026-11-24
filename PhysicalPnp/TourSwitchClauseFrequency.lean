import PhysicalPnp.PermutationPrimitiveModes
import PhysicalPnp.PermutationPrimitiveResolution
import PhysicalPnp.TourSwitchClauseAverages

/-! Put all switch settings in a single conserved register. The first clock
frequency for one routing sector occurs exactly once per satisfying setting,
with a polynomial separation from every other frequency in turns. -/
namespace PhysicalPnp.TourSwitchClauseRouter

open Std.Sat PermutationPrimitiveWave

abbrev D (F : CNF (Fin n)) := states (slots F) F.length
abbrev Register (F : CNF (Fin n)) := (Fin n→Bool) × Site (slots F) F.length
def device (F : CNF (Fin n)) := controlled (program (slots F) F)
noncomputable def line (F : CNF (Fin n)) := tone (D F)
noncomputable def lineSpace (F : CNF (Fin n)) := modes (device F) (line F)

theorem register_card (F : CNF (Fin n)) : Fintype.card (Register F)=2^n*D F := by
  simp [Register,site_card]

private theorem primitive (F : CNF (Fin n)) :
    IsPrimitiveRoot (line F) (Fintype.card (Site (slots F) F.length)) := by
  rw [site_card]; exact primitive_tone _ (lt_of_lt_of_le (by decide : 0<2) (site_count_two F))

theorem line_iff (F : CNF (Fin n)) : Present (device F) (line F) ↔ ∃a,F.eval a=true := by
  rw [device,controlled_present]
  apply exists_congr
  intro a
  exact (present_iff _ _ (Fintype.card_pos) (primitive F)).trans (full_cycle_iff F a)

theorem line_rank (F : CNF (Fin n)) : Module.finrank ℂ (lineSpace F)=(models F).card := by
  classical
  have eq:= (sectorEquiv (program (slots F) F) (line F) (0,0) (primitive F)).finrank_eq
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_subtype] at eq
  simpa only [lineSpace,device,models,full_cycle_iff] using eq

/-- A projector with this eigenspace as its range has trace equal to
the multiplicity of the line. This applies to the spectral projector. -/
theorem projector_trace (F : CNF (Fin n)) (P : (Register F→ℂ) →ₗ[ℂ] (Register F→ℂ))
    (projects : LinearMap.IsProj (lineSpace F) P) :
    LinearMap.trace ℂ _ P=((models F).card:ℂ) := by rw [projects.trace,line_rank]

noncomputable def mixedWeight (F : CNF (Fin n)) := (Module.finrank ℂ (lineSpace F):ℝ)/Fintype.card (Register F)

theorem mixed_weight (F : CNF (Fin n)) : mixedWeight F=(models F).card/((2:ℝ)^n*D F) := by
  simp [mixedWeight,line_rank,register_card]

theorem pinned_weight (target : Fin n→Bool) : mixedWeight (pinned target)=1/((2:ℝ)^n*D (pinned target)) := by
  rw [mixed_weight,pinned_count,Nat.cast_one]

theorem other_line (F : CNF (Fin n)) (z : ℂ) (present : Present (device F) z) (different : z≠line F) :
    ∃m,0<m ∧ m≤D F ∧ ∃k,k<m ∧ (tone m)^k=z ∧
      1/(D F:ℝ)^2≤circularDistance ((k:ℝ)/m) (1/(D F:ℝ)) := by
  have size : 2≤Fintype.card (Site (slots F) F.length) := by rw [site_card]; exact site_count_two F
  simpa only [site_card] using resolved (program (slots F) F) z size present (by simpa only [site_card] using different)

def rawLine (w : Word) : Prop :=
  ∃p,SpectralRawFormula.parse w=some p ∧ Present (device p.formula) (line p.formula)

theorem raw_line_iff (w : Word) : rawLine w ↔ HistoryCNF.binarySATLanguage w=true := by
  simp only [rawLine,line_iff,HistoryCNF.binarySATLanguage_correct,SpectralRawFormula.parse_sat]

theorem raw_frequency_margin (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (z : ℂ) (hit : Present (device p.formula) z) (different : z≠line p.formula) :
    ∃m,0<m ∧ m≤D p.formula ∧ ∃k,k<m ∧ (tone m)^k=z ∧
      margin w.length≤circularDistance ((k:ℝ)/m) (1/(D p.formula:ℝ)) := by
  obtain ⟨m,mp,bound,k,idx,val,far⟩:=other_line p.formula z hit different
  refine ⟨m,mp,bound,k,idx,val,le_trans ?_ far⟩
  have bound':(D p.formula:ℝ)≤2*((w.length:ℝ)+1)^2 := by exact_mod_cast (raw_sizes w p parsed).2.1
  have pos : 0<(D p.formula:ℝ) := by exact_mod_cast (show 0<D p.formula by have := site_count_two p.formula; omega)
  apply one_div_le_one_div_of_le (sq_pos_of_pos pos)
  calc (D p.formula:ℝ)^2 ≤ (2*((w.length:ℝ)+1)^2)^2 := by gcongr
       _ = _ := by ring

end PhysicalPnp.TourSwitchClauseRouter
