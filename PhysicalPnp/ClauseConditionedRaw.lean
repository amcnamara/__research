import PhysicalPnp.ClauseConditionedWork

/-! Complete raw implementation of the one-pin solver. Every returned occurrence
mask is checked on the original spelling. A failed trial is conclusive under the
semantic coordinate-slice promise. -/
namespace PhysicalPnp.ClauseConditioned.Raw

open ClauseFrontierAffine (constraints residual)
open ClauseFrontierForest.RawWork (input input_value input_work validate validate_value)
open ClauseFrontierForest.Work (Job)
open private finish finish_work row_work from PhysicalPnp.ClauseFrontierForestRawWork

def report (w : Word) : Job (Option Word) :=
  let file := ClauseLocalBlocks.parsePacked w
  match file.value with
  | none => ⟨none,0,file.work+2⟩
  | some p =>
    let setup := input p.formula
    let fit := Work.fit p.formula setup.value.1 setup.value.2
    let out := finish w p fit.value
    ⟨out.value,fit.fits,file.work+setup.work+fit.work+out.work+5⟩

theorem malformed (w : Word) (bad : SpectralRawFormula.parse w=none) :
    (report w).value=none ∧ (report w).fits=0 ∧ (report w).work≤35*(w.length+1)^3+2 := by
  simp only [report,ClauseLocalBlocks.parsePacked_value,bad,true_and]
  exact Nat.add_le_add_right (ClauseLocalBlocks.parsePacked_work _) 2

theorem parsed_value (w : Word) (p : SpectralRawFormula.Packed) (got : SpectralRawFormula.parse w=some p) :
    (report w).value=(solve p.formula).map (fun v=>(VerifierMaskHornEmit.emit w p v).value) := by
  simp only [report,ClauseLocalBlocks.parsePacked_value,got,input_value,Work.fit_value]
  change (finish w p (solve p.formula)).value=_
  cases eq : solve p.formula with
  | none => rfl
  | some v =>
    have yes := VerifierMaskHornEmit.emit_accepts w p v got (sound _ v eq)
    simp only [finish,validate_value,TourSwitchSAT.emitMask_value,yes,if_true]
    rfl

theorem checked (w out : Word) (found : (report w).value=some out) : BinarySATVerifier.accepts w out=true := by
  cases got : SpectralRawFormula.parse w with
  | none => rw [(malformed w got).1] at found; contradiction
  | some p =>
    rw [parsed_value w p got] at found
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp found
    exact VerifierMaskHornEmit.emit_accepts w p v got (sound _ _ hv)

theorem complete_on (w : Word) (p : SpectralRawFormula.Packed) (got : SpectralRawFormula.parse w=some p)
    (unary : UnaryRows (constraints p.formula) (residual p.formula)) :
    (report w).value.isSome=true ↔ HistoryCNF.BinarySAT w := by
  have erase (v : Option (ClauseFrontierAffine.Data p.names.length)) :
      (v.map (fun u=>(VerifierMaskHornEmit.emit w p u).value)).isSome=v.isSome := by cases v <;> rfl
  rw [parsed_value w p got,erase,complete p.formula unary,SpectralRawFormula.parse_sat]
  constructor
  · rintro ⟨x,yes⟩; exact ⟨p,got,x,yes⟩
  · rintro ⟨q,other,x,yes⟩
    obtain rfl : p=q := Option.some.inj (got.symm.trans other)
    exact ⟨x,yes⟩

private theorem fit_mono {n N m M e E w W f F : ℕ}
    (hn:n≤N) (hm:m≤M) (he:e≤E) (hw:w≤W) (hf:f≤F) :
    Work.fitCost n m e w f≤Work.fitCost N M E W F := by
  unfold Work.fitCost Work.flagCost ClauseFrontierForest.Work.queryCost
    ClauseFrontierFlatCount.failureBound ClauseFrontierFlatCount.Rank.bound
    ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  gcongr

def bound (L : ℕ) := 35*(L+1)^3+800000*(L+1)^4+
  Work.fitCost L L (8*L) L L + (11*L+100*(L+1)^3+7)+5

theorem polynomial (L : ℕ) : bound L≤1000000000*(L+1)^6 := by
  unfold bound Work.fitCost Work.flagCost ClauseFrontierForest.Work.queryCost
    ClauseFrontierFlatCount.failureBound ClauseFrontierFlatCount.Rank.bound
    ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  nlinarith only [Nat.zero_le L,Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4),
    Nat.zero_le (L^5),Nat.zero_le (L^6)]

/-- Counts Gaussian fits, including the final original-variable completion, and
indexed work for all parsing, grouping, fits, mask serialization and validation. -/
theorem resources (w : Word) :
    (report w).fits≤2*w.length*(w.length+1)+1 ∧ (report w).work≤1000000000*(w.length+1)^6 := by
  cases parsed : SpectralRawFormula.parse w with
  | none =>
    obtain ⟨_,fits,small⟩ := malformed w parsed
    rw [fits]
    refine ⟨Nat.zero_le _,?_⟩
    nlinarith only [small,Nat.zero_le w.length,Nat.zero_le (w.length^2),Nat.zero_le (w.length^3),
      Nat.zero_le (w.length^4),Nat.zero_le (w.length^5),Nat.zero_le (w.length^6)]
  | some p =>
    let F := p.formula
    let es := constraints F
    let cs := residual F
    obtain ⟨n,m,R⟩ := SpectralRawFormula.parameter_bounds w p parsed
    have small : cs.length≤w.length := (List.length_filter_le ..).trans m
    have width (c) (hc:c∈cs) : c.length≤w.length :=
      (row_work F c ((ClauseFrontierAffine.residual_mem F c).mp hc).1).trans R
    have eqs : es.length≤8*w.length := (ClauseFrontierAffine.constraints_size F).trans (Nat.mul_le_mul_left _ m)
    have parse := ClauseLocalBlocks.parsePacked_work w
    have setup := (input_work F).trans ((ClauseFrontierSetup.allowance_mono n R).trans (ClauseFrontierSetup.quartic _))
    obtain ⟨fits,work⟩ := Work.fit_work F es cs w.length width
    have run := work.trans (fit_mono n small eqs le_rfl R)
    have out := finish_work w p parsed (Work.fit F es cs).value
    simp only [report,ClauseLocalBlocks.parsePacked_value,parsed,input_value]
    refine ⟨fits.trans (by gcongr),LE.le.trans ?_ (polynomial _)⟩
    change (ClauseLocalBlocks.parsePacked w).work+(input F).work+(Work.fit F es cs).work+
      (finish w p (Work.fit F es cs).value).work+5 ≤ bound w.length
    unfold bound
    omega

end PhysicalPnp.ClauseConditioned.Raw
