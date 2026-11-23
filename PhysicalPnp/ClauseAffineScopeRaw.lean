import PhysicalPnp.ClauseAffineScopeLimit
import PhysicalPnp.ClauseLocalBlocksNumeric
import PhysicalPnp.ClauseRepairRaw

/-! Transfer the affine-screening fixed point through the public numeric-name
parser. On proper distinct scopes, the only candidate either program can
return is the all-false assignment. -/
namespace PhysicalPnp.ClauseAffineScopeRaw

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseLocalBlocks (scope groups fits)
open SpectralRawFormula (Packed pack)
open ParityBasis (zero)

def Eligible [DecidableEq α] (F : CNF α) :=
  (F.map scope).Nodup ∧ ∀ c∈F,(c.map Prod.fst).Nodup ∧ 2≤c.length

theorem eligible_rename [DecidableEq α] [DecidableEq β] (e : α ↪ β) (F : CNF α) :
    Eligible (F.relabel e) ↔ Eligible F := by
  have scopes : (F.relabel e).map scope=(F.map scope).map (Finset.map e) := by
    simp [CNF.relabel,List.map_map,Function.comp_def,ClauseLocalBlocks.scope_relabel]
  have row (c : CNF.Clause α) : (c.relabel e).map Prod.fst=(c.map Prod.fst).map e := by
    simp [CNF.Clause.relabel,List.map_map,Function.comp_def]
  have one (c : CNF.Clause α) :
      ((c.relabel e).map Prod.fst).Nodup ∧ 2≤(c.relabel e).length ↔ (c.map Prod.fst).Nodup ∧ 2≤c.length := by
    rw [row,List.nodup_map_iff e.injective]
    simp [CNF.Clause.relabel]
  simp only [Eligible,scopes,List.nodup_map_iff (Finset.map_injective e)]
  refine and_congr_right fun _=>⟨?_,?_⟩
  · intro h c hc
    have ok := h (c.relabel e) (List.mem_map.mpr ⟨c,hc,rfl⟩)
    exact (one c).mp ok
  · intro h c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact (one d).mpr (h d hd)

theorem packed_eligible (F : CNF ℕ) : Eligible (pack F).formula ↔ Eligible F := by
  have recover : (pack F).formula.relabel (ClauseLocalBlocks.packedNames F)=F := SpectralRawFormula.restore F
  have eq := (eligible_rename (ClauseLocalBlocks.packedNames F) (pack F).formula).symm
  rwa [recover] at eq

theorem packed_zero (F : CNF ℕ) : (pack F).formula.eval (zero _) = F.eval (fun _=>false) := by
  exact (CNF.eval_relabel (pack F).names.get (fun _=>false) (pack F).formula).symm.trans
    (congrArg (CNF.eval (fun _=>false)) (SpectralRawFormula.restore F))

private theorem load_zero (method : ClauseRepairRaw.Method) (p : Packed) (good : Eligible p.formula) :
    ClauseRepairRaw.load method p =
    if fits p.formula && p.formula.eval (zero _) then some ⟨p,zero _⟩ else none := by
  let bs := groups p.formula
  have all := ClauseAffineScopeLimit.unrestricted p.formula good.1 good.2
  have tried : method.tryBlocks bs =
      if ClauseLocalAffine.validates bs (zero _) then some (zero _) else none := by
    cases method with
    | linear => exact ClauseAffineFixedPoint.verdict bs all 0
    | filtered => exact ClauseAffineFixedPoint.verdict bs all 1
  cases small : fits p.formula with
  | false => simp [ClauseRepairRaw.load,small]
  | true =>
    have correct : ClauseLocalAffine.validates bs (zero _) = p.formula.eval (zero _) :=
      Bool.eq_iff_iff.mpr ((ClauseLocalAffine.validates_iff bs _).trans
        (ClauseLocalBlocks.exact p.formula ((ClauseLocalBlocks.fits_iff ..).mp small) _))
    rw [correct] at tried
    change method.tryBlocks (groups p.formula)=_ at tried
    cases pass : p.formula.eval (zero _) <;> simp [ClauseRepairRaw.load,small,tried,pass]

/-- The complete raw option, including the actual reconstructed assignment
on a successful run. Oversize scopes are rejected by the ordinary loader. -/
theorem raw_verdict (method : ClauseRepairRaw.Method) (w : Word) (F : CNF ℕ)
    (parsed : HistoryCNF.parse w=some F) (good : Eligible F) :
    ClauseRepairRaw.search method w =
    if fits (pack F).formula && F.eval (fun _=>false) then some ⟨pack F,zero _⟩ else none := by
  have decoded : SpectralRawFormula.parse w=some (pack F) := by simp [SpectralRawFormula.parse,parsed]
  rw [ClauseRepairRaw.search,decoded]
  change ClauseRepairRaw.load method (pack F)=_
  rw [load_zero method _ ((packed_eligible F).mpr good),packed_zero]

theorem raw_failure (method : ClauseRepairRaw.Method) (w : Word) (F : CNF ℕ)
    (parsed : HistoryCNF.parse w=some F) (good : Eligible F) (fail : F.eval (fun _=>false)=false) :
    ClauseRepairRaw.search method w=none := by simp [raw_verdict method w F parsed good,fail]

/-- No restriction on the size of a natural name or its valid binary spelling. -/
theorem renamed_failure (method : ClauseRepairRaw.Method) (w : Word) (F : Formula n) (e : Fin n ↪ ℕ)
    (parsed : HistoryCNF.parse w=some (F.relabel e)) (good : Eligible F) (fail : F.eval (zero n)=false) :
    ClauseRepairRaw.search method w=none := by
  apply raw_failure method w _ parsed ((eligible_rename e F).mpr good)
  exact (CNF.eval_relabel e (fun _=>false) F).trans fail

theorem serialized_failure (method : ClauseRepairRaw.Method) (F : Formula n) (good : Eligible F)
    (fail : F.eval (zero n)=false) : ClauseRepairRaw.search method (HistoryCNF.serialize F)=none :=
  renamed_failure method _ F Fin.valEmbedding (HistoryCNF.parse_serialize F) good fail

theorem packed_every_round (w : Word) (F : CNF ℕ) (p : Packed) (parsed : HistoryCNF.parse w=some F)
    (found : SpectralRawFormula.parse w=some p) (good : Eligible F) (k : ℕ) :
    (ClauseAffineFilter.refineBlocks^[k]) (groups p.formula)=groups p.formula := by
  have equal : p=pack F := by simpa [SpectralRawFormula.parse,parsed] using found.symm
  subst p
  have well := (packed_eligible F).mpr good
  exact ClauseAffineScopeLimit.every_round _ well.1 well.2 k

end PhysicalPnp.ClauseAffineScopeRaw
