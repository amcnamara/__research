import PhysicalPnp.SpectralRawSearch
import PhysicalPnp.ClauseSpectralCount

/-! Count models of a public binary formula on its distinct occurring
variable names. All other natural-number labels take the default value false.
Malformed syntax, insufficient moments and a certified zero are distinct. -/

namespace PhysicalPnp.SpectralRawCount

open Std.Sat
open SpectralRawFormula (Packed parse pack names extend restrict)
open private slot from PhysicalPnp.SpectralRawFormula

def CanonicalModels (F : CNF ℕ) :=
  { a : ℕ → Bool // F.eval a=true ∧ ∀ v, v∉names F → a v=false }

private theorem outside (F : CNF ℕ) (a : Fin (pack F).names.length → Bool)
    (v : ℕ) (h : v∉names F) : extend (pack F) a v=false := by
  have missed : ¬(names F).idxOf v < (names F).length := fun lt => h (List.idxOf_lt_length_iff.mp lt)
  simp [extend,slot,pack,missed]

private theorem restore (F : CNF ℕ) (a : CanonicalModels F) :
    extend (pack F) (restrict (pack F) a.val)=a.val := by
  funext v
  by_cases h : v∈names F
  · have lt := List.idxOf_lt_length_iff.mpr h
    simp [extend,restrict,slot,pack,lt,List.idxOf_get]
  · rw [outside F _ v h,a.property.2 v h]

theorem model_test (F : CNF ℕ) (a : Fin (pack F).names.length → Bool) :
    F.eval (extend (pack F) a)=true ↔ (pack F).formula.eval a=true := by
  rw [←HotReadout.violations_zero, SpectralRawFormula.extend_energy, EqualityChainCut.zero_violations]

def models (F : CNF ℕ) : ParsimoniousCNF.Models (pack F).formula ≃ CanonicalModels F where
  toFun a := ⟨extend (pack F) a.val,(model_test F _).mpr a.property,outside F a.val⟩
  invFun a := ⟨restrict (pack F) a.val,(model_test F _).mp (by rw [restore F a]; exact a.property.1)⟩
  left_inv _ := Subtype.ext (SpectralRawFormula.restrict_extend ..)
  right_inv a := Subtype.ext (restore F a)

theorem cardinality (F : CNF ℕ) :
    ClauseSpectralCompleteness.modelCount (pack F).formula=Nat.card (CanonicalModels F) := by
  rw [←Nat.card_congr (models F),Nat.card_eq_fintype_card]
  simp [ClauseSpectralCompleteness.modelCount,ParsimoniousCNF.Models,Fintype.card_subtype]

inductive Result where
  | malformed
  | unresolved
  | counted (value : ℚ)
  deriving Repr, DecidableEq

def run (budget : Packed → ℕ) (x : Word) : Result :=
  match parse x with
  | none => .malformed
  | some p => match ClauseSpectralCount.count p.formula (budget p) with
    | none => .unresolved
    | some q => .counted q

theorem invalid (x : Word) (bad : HistoryCNF.parse x=none) (budget : Packed → ℕ) :
    run budget x=.malformed := by simp [run,SpectralRawFormula.parse,bad]

theorem parsed (x : Word) (F : CNF ℕ) (ok : HistoryCNF.parse x=some F) (budget : Packed → ℕ) :
    run budget x = if (ClauseSpectralSupport.levels (pack F).formula).card≤budget (pack F)
      then .counted (Nat.card (CanonicalModels F):ℚ) else .unresolved := by
  by_cases small : (ClauseSpectralSupport.levels (pack F).formula).card≤budget (pack F)
    <;> simp [run,SpectralRawFormula.parse,ok,ClauseSpectralCount.result,cardinality,small]

theorem full (x : Word) (F : CNF ℕ) (ok : HistoryCNF.parse x=some F) :
    run (fun p => p.formula.length-1) x=.counted (Nat.card (CanonicalModels F):ℚ) := by
  simp [run,SpectralRawFormula.parse,ok,ClauseSpectralCount.counted_full,cardinality]

end PhysicalPnp.SpectralRawCount
