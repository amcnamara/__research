import PhysicalPnp.ClausePairBlindPinRaw
import PhysicalPnp.ClausePairFlatVerdict

/-! On any parsed numeric input with one proper clause per triple,
the grouped readout realizes all four values of each observable pair.
The original all-false valuation determines the executable repair result. -/
namespace PhysicalPnp.ClausePairBlindPin
open Std.Sat (CNF)
open SpectralRawFormula (Packed)
open ClauseLocalAffine (Block)
open ClauseLocalBlocks (groups)
open ClauseImplicationTernaryCover (detect pairs named repair)

theorem raw_pairs (F : CNF ℕ) (w : Word) (p : Packed) (spelling : HistoryCNF.parse w=some F)
    (parsed : SpectralRawFormula.parse w=some p) (shape : Shape F) :
    detect p.formula=[] ∧ pairs p.formula=[] ∧
    ∀ (B : Block p.names.length), B∈groups p.formula → ∀u v, u∈B.address → v∈B.address → u≠v →
      ∀a b, named B u v a b=true := by
  have preserved := (raw_shape F w p spelling parsed).mpr shape
  have size := ClausePairFlat.three_of_proper p.formula preserved.2
  exact ⟨ClausePairFlat.no_edges p.formula preserved.1 size,ClausePairFlat.no_cycles p.formula preserved.1 size,
    ClausePairFlat.four_pairs p.formula preserved.1 size⟩

theorem raw_verdict (F : CNF ℕ) (w : Word) (p : Packed) (spelling : HistoryCNF.parse w=some F)
    (parsed : SpectralRawFormula.parse w=some p) (shape : Shape F) :
    repair p.formula=if F.eval (fun _=>false) then some (Vector.replicate p.names.length false) else none := by
  have preserved := (raw_shape F w p spelling parsed).mpr shape
  have checked := ClausePairFlat.proper_verdict p.formula preserved.1 preserved.2
  rwa [show p.formula.eval (ParityBasis.zero _)=F.eval (fun _=>false) from raw_zero F w p spelling parsed] at checked

end PhysicalPnp.ClausePairBlindPin
