import PhysicalPnp.ClauseMatchedPairsSyndromeReader
import PhysicalPnp.ClauseSyndromeGrouping

/-! The grouping algorithm runs on the numbered columns of the matched SAT
board. Its original cell indices are retained through grouping, subsequent
decoding, and independent verification on the original word. -/
namespace PhysicalPnp.ClauseMatchedPairs.Syndrome

open LocalReferenceSpin (Formula literalCount)
open ClauseSyndrome (Cell)

def cellVector (F : Formula n) : Vector (Cell (compile F).equations.length) (groups F).length :=
  let order:=groups F
  let eqs:=(compile F).equations
  Vector.ofFn (fun i : Fin order.length=>cell eqs (addresses F (order.get i)))

def discoveredPlan (F : Formula n) (k : ℕ) : Plan F :=
  let cols:=cellVector F
  let found:=ClauseSyndrome.Grouping.discover cols k
  indexPlan F found.labels (ClauseSyndrome.Grouping.permutation cols k)

theorem discovered_cells (F : Formula n) (k : ℕ) :
    (discoveredPlan F k).cells=(ClauseSyndrome.Grouping.discover (cellVector F) k).groups (cellVector F) := by
  simp [discoveredPlan,indexPlan,Plan.cells,arrangedCells,ClauseSyndrome.Grouping.Plan.groups,ClauseSyndrome.Grouping.materialize,
    List.map_map,Function.comp_def,cellVector,Vector.get]

/-- Counts calls to the promotion test during discovery. Gaussian operations
within a call and subsequent solution search are separate costs. -/
theorem raw_tests (w : Word) (p : SpectralRawFormula.Packed) (ok : SpectralRawFormula.parse w=some p) (k : ℕ) :
    (ClauseSyndrome.Grouping.discover (cellVector p.formula) k).tested ≤ 2*w.length*(k*(2*w.length+1)^k) := by
  have ⟨names,bits⟩:=SpectralRawFormula.parse_budget w p ok
  have size:=(cells_count p.formula)
  simp only [physicalCells,List.length_map,literalCount] at size
  have bound : (groups p.formula).length≤2*w.length := by omega
  exact (ClauseSyndrome.Grouping.comparisons (cellVector p.formula) k).trans (Nat.mul_le_mul bound
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

def readGrouped (k : ℕ) := readWith (fun p=>discoveredPlan p.formula k)

theorem grouped_checked (k : ℕ) (w bits : Word) (hit : readGrouped k w=some bits) :
    BinarySATVerifier.accepts w bits=true := checked _ _ _ hit

theorem grouped_complete (k : ℕ) (w : Word) : (readGrouped k w).isSome=true ↔ HistoryCNF.BinarySAT w :=
  complete _ w

theorem grouped_none (k : ℕ) (w : Word) : readGrouped k w=none ↔ ¬HistoryCNF.BinarySAT w := none_iff _ w

end PhysicalPnp.ClauseMatchedPairs.Syndrome
