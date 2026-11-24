import PhysicalPnp.ClauseSyndromeCutStream
import PhysicalPnp.ClauseMatchedPairsSyndromeBackend

/-! The same ordered search returns physical settings in source order, so
the original raw SAT verifier can validate their restored occurrence mask. -/
namespace PhysicalPnp.ClauseSyndrome.Cut

open ClauseMatchedPairs.Syndrome

def backend : Backend where
  run gs t := (streamReport gs.flatten t).value
  sound gs t ks h := sound gs.flatten t ks (by simpa only [stream_value] using h)
  complete gs t := by rw [stream_value]; exact complete gs.flatten t

def rawWith (plan : Planner) := readUsing backend plan

/-- A fixed order derived solely from the ordinary input file. -/
def raw := rawWith (fun p=>defaultPlan p.formula)

theorem checked (w mask : Word) (ok : raw w=some mask) :
    BinarySATVerifier.accepts w mask=true := using_checked _ _ _ _ ok

theorem raw_complete (w : Word) : (raw w).isSome=true ↔ HistoryCNF.BinarySAT w :=
  using_complete _ _ w

theorem raw_verdict (w : Word) : (raw w).isSome=HistoryCNF.binarySATLanguage w :=
  Bool.eq_iff_iff.mpr ((raw_complete w).trans (HistoryCNF.binarySATLanguage_correct w).symm)

/-- Native polynomial decidability of this verdict on every raw spelling is
equivalent to the ordinary class equality. -/
theorem native_iff : InP (fun w=>(raw w).isSome) ↔ PEqualsNP := by
  rw [show (fun w=>(raw w).isSome)=HistoryCNF.binarySATLanguage from funext raw_verdict]
  exact HistoryWriter.Reduction.raw_sat_iff

theorem default_cells (F : LocalReferenceSpin.Formula n) :
    (defaultPlan F).cells.flatten=physicalCells F := by
  rw [Plan.flatten_cells]
  change arrangedCells F (triples (groups F)).flatten=physicalCells F
  rw [triples_flat]
  rfl

/-- Search-stage cost on the actual ordered board extracted from the parsed
file. The syntactic parser, board construction, mask writer and verification
are upstream and downstream of this particular meter. -/
theorem raw_search_work (w : Word) (p : SpectralRawFormula.Packed)
    (parsed : SpectralRawFormula.parse w=some p) (P : Plan p.formula) :
    (streamReport P.cells.flatten (physicalTarget p.formula)).work ≤
      330*(2*w.length+1)^3*2^(width P.cells.flatten) := by
  have ⟨names,bits⟩ := SpectralRawFormula.parse_budget w p parsed
  have size := cells_count p.formula
  simp only [physicalCells,List.length_map,LocalReferenceSpin.literalCount] at size
  have eqs := (ClauseMatchedPairs.raw_bounds w p parsed).2
  simp only [ClauseMatchedPairs.publish,ClauseMatchedPairs.Board.relabel,List.length_map] at eqs
  have er : (ClauseMatchedPairs.compile p.formula).equations.length≤2*w.length := by omega
  have cells : P.cells.flatten.length≤2*w.length := by
    rw [P.flatten_cells,arrangedCells,List.length_map,P.covers.length_eq]
    omega
  calc
    _ ≤ _ := stream_bound _ _
    _ ≤ 330*(2*w.length+1)^2*(2*w.length+1)*2^(width P.cells.flatten) := by gcongr
    _ = _ := by ring

end PhysicalPnp.ClauseSyndrome.Cut
