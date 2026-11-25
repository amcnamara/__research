import PhysicalPnp.TernaryGridDecision
import PhysicalPnp.TernaryGridWitness
import PhysicalPnp.WiringTernaryRead

/-! Extract parameters with nonvanishing product, decode field values,
and recheck the original Boolean clauses. Both the recognized false and
true verdicts have raw binary SAT semantics. -/
namespace PhysicalPnp.TernaryGridPolynomial

open WiringResidue (Wiring formula)
open WiringTernary (realize NowhereZero)

theorem chart_point (C : WiringTernary.Chart n d) (x : Point d) :
    value (contract (chartFactors C)) x≠0 ↔ NowhereZero (realize C x) := by
  rw [contract_value]
  have nz (l : List (Factor d)) : (l.map (fun f=> f.eval x)).prod≠0 ↔ ∀ f∈l, f.eval x≠0 := by
    induction l with
    | nil => simp
    | cons f tail ih => simp [ih]
  rw [nz]
  simp [chartFactors,List.mem_ofFn,NowhereZero,realize,asFactor_eval]

def candidate (C : WiringTernary.Chart n d) : Fin n→Bool :=
  let t := contract (chartFactors C)
  WiringTernary.lower ∘ realize C (witness t)

theorem candidate_valid (W : Wiring (Fin n)) (C : WiringTernary.Chart n n)
    (chart : WiringTernary.eliminate W=some C) (live : runChart C=true) :
    (formula W).eval (candidate C)=true := by
  let t := contract (chartFactors C)
  let v := realize C (witness t)
  have nonzero : NowhereZero v := (chart_point C _).mp ((witness_iff t).mpr live)
  have equations := (WiringTernary.chart_image W C chart v).mp ⟨_,rfl⟩
  exact WiringTernary.lower_models W v equations nonzero

/-- Every candidate is checked against the input junctions. -/
def search (W : Wiring (Fin n)) : Option (Fin n→Bool) := do
  let C ← WiringTernary.eliminate W
  let x := candidate C
  if (formula W).eval x then return x else none

theorem search_model (W : Wiring (Fin n)) (x : Fin n→Bool) (found : search W=some x) :
    (formula W).eval x=true := by
  cases eq : WiringTernary.eliminate W with
  | none => simp [search,eq] at found
  | some C =>
    cases good : (formula W).eval (candidate C) <;> simp [search,eq,good] at found
    simpa [←found] using good

theorem search_iff (W : Wiring (Fin n)) : (search W).isSome=true ↔
    HistoryCNF.BinarySAT (HistoryCNF.serialize (formula W)) := by
  constructor
  · intro out
    obtain ⟨x,h⟩:=Option.isSome_iff_exists.mp out
    exact (HistoryCNF.serialize_sat_iff _).mpr ⟨x,search_model W x h⟩
  · intro yes
    cases eq : WiringTernary.eliminate W with
    | none => exact False.elim (WiringTernary.impossible W eq yes)
    | some C =>
      have live := (runChart_iff C).mpr ((WiringTernary.emit_iff_chart W C eq).mp yes)
      simp [search,eq,candidate_valid W C eq live]

def rawRead (w : Word) : Option Bool := do
  let p ← SpectralRawFormula.parse w
  let W ← WiringTernary.parseRows p.formula
  return run W

theorem rawRead_iff (w : Word) (p : SpectralRawFormula.Packed) (parsed : SpectralRawFormula.parse w=some p)
    (W : Wiring (Fin p.names.length)) (rows : WiringTernary.parseRows p.formula=some W) :
    rawRead w=some (HistoryCNF.binarySATLanguage w) := by
  classical
  have raw : HistoryCNF.BinarySAT w ↔ HistoryCNF.BinarySAT (HistoryCNF.serialize (formula W)) := by
    rw [SpectralRawFormula.parse_sat,HistoryCNF.serialize_sat_iff,parsed]
    simp [WiringTernary.parseRows_eq p.formula W rows]
  have value : run W=HistoryCNF.binarySATLanguage w := by
    apply Bool.eq_iff_iff.mpr
    rw [HistoryCNF.binarySATLanguage_correct]
    exact (decides_wiring W).trans raw.symm
  simp [rawRead,parsed,rows,value]

end PhysicalPnp.TernaryGridPolynomial
