import PhysicalPnp.ClauseFrontierForestWork
import PhysicalPnp.ClauseFrontierSetupRaw
import PhysicalPnp.TourSwitchSATMaskScan

/-! The raw forest reader reuses its classified clause scopes to retain
literal rows, emits an occurrence mask in the supplied spelling, and runs
the public verifier on that word and mask. -/
namespace PhysicalPnp.ClauseFrontierForest.RawWork

open Std.Sat (CNF)
open ClauseEnergyPolynomial (Meter)
open SpectralRawFormula (Packed)
open LocalReferenceSpin (Formula)
open ClauseFrontierAffine (Scope Data constraints residual)
open ClauseLocalBlocks (label keys Tagged scope)
open ClauseFrontierSetup (seek seek_value uniqueScopes uniqueScopes_value classify classify_value)
open ClauseFrontierForest.Work (prepareReport lowerReport walkReport)
open private sizes from PhysicalPnp.ClauseFrontierSetupRaw
open private unique from PhysicalPnp.ClauseWalshTemplateCost

private def keepRows (ss : List (Scope n)) : List (Tagged n)→Meter (Formula n)
  | [] => ⟨[],1⟩
  | t::ts =>
    let hit := seek t.1 ss
    let later := keepRows ss ts
    ⟨if hit.value then later.value else t.2::later.value, later.work+hit.work+3⟩

private theorem keep_value (ss : List (Scope n)) (F : Formula n) :
    (keepRows ss (label F)).value=F.filter (fun c=>!(ss.contains (scope c))) := by
  induction F with
  | nil => rfl
  | cons c F ih => by_cases h:scope c∈ss <;>
      simp [keepRows,label,seek_value,List.contains_eq_mem,h] at ih ⊢ <;> exact ih

private theorem keep_work (ss : List (Scope n)) (ts : List (Tagged n)) :
    (keepRows ss ts).work≤(ClauseFrontierSetup.remaining ss ts).work := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (keepRows ss ts).work+(seek t.1 ss).work+3≤
      (ClauseFrontierSetup.remaining ss ts).work+(seek t.1 ss).work+3*t.2.length+3
    omega

/-- Keep the residual rows themselves for failure counts. This skips
the separate deduplication of exposed coordinates needed by affine search. -/
def input (F : Formula n) : Meter (List (ClauseLocalAffine.Equation n) × Formula n) :=
  let ts := ClauseLocalBlocks.labelMeter F
  let ks := uniqueScopes (ts.value.1.map Prod.fst)
  let table := classify ts.value.1 ks.value
  let rs := keepRows table.value.2 ts.value.1
  ⟨(table.value.1,rs.value),ts.work+3*ts.value.1.length+ks.work+table.work+rs.work+8⟩

theorem input_value (F : Formula n) : (input F).value=(constraints F,residual F) := by
  simp only [input,ClauseLocalBlocks.label_value,uniqueScopes_value]
  change ((classify (label F) (keys (label F))).value.1,
    (keepRows (classify (label F) (keys (label F))).value.2 (label F)).value)=_
  rw [classify_value,keep_value]
  rfl

theorem input_work (F : Formula n) : (input F).work≤ClauseFrontierSetup.allowance n (LocalCNF.records F) := by
  apply le_trans _ (ClauseFrontierSetup.prepare_work F)
  let ts := ClauseLocalBlocks.labelMeter F
  let ks := uniqueScopes (ts.value.1.map Prod.fst)
  let table := classify ts.value.1 ks.value
  let names := ClauseFrontierSetup.remaining table.value.2 ts.value.1
  let shared := ts.work+3*ts.value.1.length+ks.work+table.work
  change shared+(keepRows table.value.2 ts.value.1).work+8≤shared+names.work+(unique names.value).work+8
  have h : (keepRows table.value.2 ts.value.1).work≤names.work := keep_work ..
  omega

private def select (F : Formula n) (es : List (ClauseLocalAffine.Equation n)) (cs : Formula n) :
    Meter (Option (Data n)) :=
  let p := prepareReport es cs
  let estimate := lowerReport p.value es
  if 0<estimate.value then
    let child := walkReport p.value (List.finRange n) es
    ⟨child.value,p.work+estimate.work+child.work+4*n+7⟩
  else if p.value.certified then ⟨none,p.work+estimate.work+4⟩ else
    let backup := ClauseFrontierSetup.evaluate F
    ⟨backup.value.result,p.work+estimate.work+backup.work+5⟩

private theorem select_value (F : Formula n) : (select F (constraints F) (residual F)).value=solve F := by
  simp only [select,solve,plan,Work.prepare_value,Work.lower_value]
  split
  · exact Work.walk_value ..
  · split <;> simp_all [ClauseFrontierSetup.evaluate_value]

private theorem select_work (F : Formula n) (ok : (plan F).certified=true) :
    (select F (constraints F) (residual F)).work ≤
      (Work.certifiedReport (constraints F) (residual F)).work+1 := by
  have h : (prepareReport (constraints F) (residual F)).value.certified=true := by simpa [Work.prepare_value,plan] using ok
  simp only [select,Work.certifiedReport,h,if_true]
  split <;> dsimp only <;> omega

private def number : Word→Meter ℕ
  | true::b::xs =>
    let tail := number xs
    ⟨Nat.bit b tail.value,tail.work+3*tail.value.size+8⟩
  | _ => ⟨0,1⟩

private theorem bit_size (b : Bool) (t : ℕ) : (Nat.bit b t).size≤t.size+1 := by
  by_cases h:Nat.bit b t=0
  · simp [h]
  · rw [Nat.size_bit h]

private theorem number_spec : ∀x : Word,(number x).value=BinarySATGrammar.address x ∧
    (number x).value.size≤x.length ∧ (number x).work≤8*(x.length+1)^2
  | [] => by norm_num [number,BinarySATGrammar.address,BinarySATGrammar.digits]
  | false::xs => by
    refine ⟨rfl,by simp [number],?_⟩
    have pos : 0<(xs.length+1+1)^2 := by positivity
    change 1≤8*(xs.length+1+1)^2
    omega
  | [true] => by norm_num [number,BinarySATGrammar.address,BinarySATGrammar.digits]
  | true::b::xs => by
    obtain ⟨v,sz,w⟩ := number_spec xs
    have bit := bit_size b (number xs).value
    simp only [number,BinarySATGrammar.address,BinarySATGrammar.digits,List.foldr_cons,List.length_cons]
    refine ⟨congrArg (Nat.bit b) v,by omega,?_⟩
    nlinarith only [w,sz,Nat.zero_le xs.length]

abbrev Marked := BinarySATVerifier.Lit

private def gather : Word→Word→Meter (List Marked)
  | a::xs,f::fs =>
    let rest := gather xs fs
    if f then
      let addr := number xs
      ⟨(addr.value,a)::rest.value,addr.work+rest.work+4⟩
    else ⟨rest.value,rest.work+2⟩
  | _,_ => ⟨[],1⟩

private theorem gather_value (x bits : Word) : (gather x bits).value=BinarySATGrammar.selected x bits := by
  induction x generalizing bits with
  | nil => rfl
  | cons a xs ih =>
    cases bits with
    | nil => rfl
    | cons f fs => cases f <;> simp [gather,BinarySATGrammar.selected,ih,(number_spec xs).1]

private theorem gather_bound (x bits : Word) (L : ℕ) (small : x.length≤L) :
    (gather x bits).value.length≤x.length ∧ (∀z∈(gather x bits).value,z.1.size≤L) ∧
      (gather x bits).work≤1+x.length*(8*(L+1)^2+4) := by
  induction x generalizing bits with
  | nil => simp [gather]
  | cons a xs ih =>
    have lt : xs.length≤L := (Nat.le_succ _).trans small
    cases bits with
    | nil => simp [gather]
    | cons f fs =>
      obtain ⟨cnt,wide,work⟩ := ih fs lt
      obtain ⟨_,sz,num⟩ := number_spec xs
      have top := num.trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left (Nat.add_le_add_right lt 1) 2))
      cases f <;> simp only [gather,Bool.false_eq_true,if_false,if_true,List.length_cons,
        Nat.add_mul,one_mul,List.forall_mem_cons]
      · exact ⟨by omega,wide,by omega⟩
      · exact ⟨by omega,⟨sz.trans lt,wide⟩,by omega⟩

private def every (f : α→Meter Bool) : List α→Meter Bool
  | [] => ⟨true,1⟩
  | a::xs =>
    let top := f a
    if top.value then let r := every f xs; ⟨r.value,top.work+r.work+2⟩ else ⟨false,top.work+2⟩

private theorem every_value (f : α→Meter Bool) (xs : List α) : (every f xs).value=xs.all (fun a=>(f a).value) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e:(f a).value <;> simp [every,e,ih]

private theorem every_work (f : α→Meter Bool) (xs : List α) (C : ℕ) (cap : ∀a∈xs,(f a).work≤C) :
    (every f xs).work≤1+xs.length*(C+2) := by
  induction xs with
  | nil => simp [every]
  | cons a xs ih =>
    have first := cap a List.mem_cons_self
    have tail := ih (fun c hc=>cap c (List.mem_cons_of_mem _ hc))
    simp only [every,List.length_cons,Nat.add_mul,one_mul]
    split <;> (try dsimp only) <;> omega

private def pairs (xs : List Marked) : Meter Bool :=
  every (fun a=>every (fun b=>
    ⟨BinarySATVerifier.compatible a b,2*(a.1.size+b.1.size)+6⟩) xs) xs

private theorem pairs_value (xs : List Marked) : (pairs xs).value=BinarySATVerifier.agree xs xs := by
  simp [pairs,every_value,BinarySATVerifier.agree,BinarySATVerifier.against]

private theorem pairs_budget (xs : List Marked) (L : ℕ) (num : xs.length≤L) (wide : ∀z∈xs,z.1.size≤L) :
    (pairs xs).work≤1+L*(3+L*(4*L+8)) := by
  have r := every_work (fun a : Marked=>every (fun b : Marked=>⟨BinarySATVerifier.compatible a b,
    2*(a.1.size+b.1.size)+6⟩) xs) xs (1+L*(4*L+8)) (fun a ha=>by
      have h := every_work (fun b : Marked=>⟨BinarySATVerifier.compatible a b,2*(a.1.size+b.1.size)+6⟩) xs
        (4*L+6) (fun b hb=>by have u:=wide a ha; have v:=wide b hb; dsimp only; omega)
      exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ num) 1))
  change _≤_
  exact r.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ num) 1).trans_eq (by ring))

/-- Replay the raw marking grammar and compare the decoded numeric names
of selected signs. Long address spellings are charged for their digits and
integer widths, including redundant high zeroes. -/
def validate (x bits : Word) : Meter Bool :=
  let grammar := BinarySATVerifier.pass .top x bits
  let first := 24*(x.length+bits.length+1)
  if grammar then
    let marks := gather x bits
    let checks := pairs marks.value
    ⟨checks.value,first+marks.work+checks.work+3⟩
  else ⟨false,first+1⟩

theorem validate_value (x bits : Word) : (validate x bits).value=BinarySATVerifier.accepts x bits := by
  cases h:BinarySATVerifier.pass .top x bits <;> simp [validate,BinarySATVerifier.accepts,h,pairs_value,gather_value]

theorem validate_work (x bits : Word) (size : bits.length≤x.length) : (validate x bits).work≤100*(x.length+1)^3 := by
  obtain ⟨count,wide,collect⟩ := gather_bound x bits x.length le_rfl
  have tests := pairs_budget _ x.length count wide
  simp only [validate]
  split <;> (try dsimp only) <;> nlinarith only [collect,tests,size,Nat.zero_le x.length,
    Nat.zero_le (x.length^2),Nat.zero_le (x.length^3)]

private def finish (w : Word) (p : Packed) : Option (Data p.names.length)→Meter (Option Word)
  | none => ⟨none,1⟩
  | some v =>
    let output := TourSwitchSAT.emitMask w p v
    let valid := validate w output.value
    ⟨if valid.value then some output.value else none,output.work+valid.work+3⟩

private theorem finish_work (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (v : Option (Data p.names.length)) : (finish w p v).work≤11*w.length+100*(w.length+1)^3+7 := by
  cases v with
  | none => change 1≤_; omega
  | some v =>
    have written := VerifierMaskHornEmit.emit_work w p v parsed
    have trueLength : (TourSwitchSAT.emitMask w p v).value.length=w.length := by
      rw [TourSwitchSAT.emitMask_value,VerifierMaskHornEmit.emit_length]
    have audited := validate_work w (TourSwitchSAT.emitMask w p v).value trueLength.le
    change (TourSwitchSAT.emitMask w p v).work+(validate w (TourSwitchSAT.emitMask w p v).value).work+3≤_
    rw [TourSwitchSAT.emitMask_work]
    omega

/-- The optional fallback is entered only after an uncertified zero estimate.
Both paths send any resulting dense witness to the same raw mask validator. -/
def report (w : Word) : Meter (Option Word) :=
  let parsed := ClauseLocalBlocks.parsePacked w
  match parsed.value with
  | none => ⟨none,parsed.work+2⟩
  | some p =>
    let kernel := input p.formula
    let v := select p.formula kernel.value.1 kernel.value.2
    let written := finish w p v.value
    ⟨written.value,parsed.work+kernel.work+v.work+written.work+5⟩

theorem report_value (w : Word) : (report w).value=ClauseFrontierForest.raw w := by
  cases parsed : SpectralRawFormula.parse w with
  | none => simp [report,ClauseFrontierForest.raw,ClauseLocalBlocks.parsePacked_value,parsed]
  | some p =>
    simp only [report,ClauseFrontierForest.raw,ClauseLocalBlocks.parsePacked_value,parsed,input_value,select_value]
    cases found : solve p.formula with
    | none => simp [found,finish]
    | some v =>
      have yes := VerifierMaskHornEmit.emit_accepts w p v parsed (solve_sound p.formula v found)
      have code := VerifierMaskHornEmit.emit_eq w p v parsed
      rw [code] at yes
      simp [finish,validate_value,TourSwitchSAT.emitMask_value,yes,TourSwitchClauseRouter.nativeMask,code,found]

theorem verdict (w : Word) : (report w).value.isSome=HistoryCNF.binarySATLanguage w := by
  rw [report_value,raw_verdict]

theorem checked (w out : Word) (yes : (report w).value=some out) : BinarySATVerifier.accepts w out=true :=
  ClauseFrontierForest.raw_checked w out ((report_value w).symm.trans yes)

theorem malformed_work (w : Word) (bad : SpectralRawFormula.parse w=none) :
    (report w).value=none ∧ (report w).work≤35*(w.length+1)^3+2 := by
  simp only [report,ClauseLocalBlocks.parsePacked_value,bad,true_and]
  exact Nat.add_le_add_right (ClauseLocalBlocks.parsePacked_work w) 2

private theorem row_work (F : Formula n) (c : CNF.Clause (Fin n)) (inF : c∈F) :
    c.length≤LocalCNF.records F := by
  induction F with
  | nil => cases inF
  | cons a F ih =>
    change c.length≤1+a.length+LocalCNF.records F
    obtain rfl|tail := List.mem_cons.mp inF
    · omega
    · exact (ih tail).trans (Nat.le_add_left ..)

open private earCost parentCost from PhysicalPnp.ClauseFrontierForestWork

private theorem kernel_mono {m M n N e E w W : ℕ} (a:m≤M) (b:n≤N) (c:e≤E) (d:w≤W) :
    Work.certifiedCost m n e w≤Work.certifiedCost M N E W := by
  unfold Work.certifiedCost Work.prepareCost Work.walkCost Work.lowerCost Work.volumeCost parentCost earCost
    Work.queryCost ClauseFrontierFlatCount.failureBound ClauseFrontierFlatCount.Rank.bound
    ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  gcongr

def bound (L : ℕ) := 35*(L+1)^3+800000*(L+1)^4+Work.certifiedCost L L (8*L) L+
  11*L+100*(L+1)^3+13

theorem polynomial (L : ℕ) : bound L≤1000000000*(L+1)^7 := by
  unfold bound Work.certifiedCost Work.prepareCost Work.walkCost Work.lowerCost Work.volumeCost parentCost earCost
    Work.queryCost ClauseFrontierFlatCount.failureBound ClauseFrontierFlatCount.Rank.bound
    ClauseLocalAffineWork.gaussianBound ClauseLocalAffineWork.pivotBound
  ring_nf
  omega

theorem certified_bound (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (cert : (plan p.formula).certified=true) : (report w).work≤bound w.length := by
  let F := p.formula
  let es := constraints F
  let cs := residual F
  obtain ⟨n,r⟩ := sizes w p parsed
  have size := (LocalCNF.counts_le_records F).1.trans r
  have e := (ClauseFrontierAffine.constraints_size F).trans (Nat.mul_le_mul_left 8 size)
  have small : cs.length≤w.length := (List.length_filter_le ..).trans size
  have width (c) (h:c∈cs) : c.length≤w.length :=
    (row_work F c ((ClauseFrontierAffine.residual_mem F c).mp h).1).trans r
  have parser := ClauseLocalBlocks.parsePacked_work w
  have setup := (input_work F).trans
    ((ClauseFrontierSetup.allowance_mono n r).trans (ClauseFrontierSetup.quartic w.length))
  have budget := (Work.certified_budget es cs w.length width).2.trans (kernel_mono small n e le_rfl)
  have selected := (select_work F cert).trans (Nat.add_le_add_right budget 1)
  let candidate := (select F es cs).value
  have done := finish_work w p parsed candidate
  simp only [report,ClauseLocalBlocks.parsePacked_value,parsed,input_value]
  change (ClauseLocalBlocks.parsePacked w).work+(input F).work+(select F es cs).work+
    (finish w p candidate).work+5≤bound w.length
  unfold bound
  dsimp only [es,cs] at *
  omega

/-- Complete indexed cost from the raw file to its independently validated
occurrence mask, on every parsed instance with a certified forest. -/
theorem certified_work (w : Word) (p : Packed) (parsed : SpectralRawFormula.parse w=some p)
    (cert : (plan p.formula).certified=true) : (report w).work≤1000000000*(w.length+1)^7 :=
  (certified_bound w p parsed cert).trans (polynomial w.length)

end PhysicalPnp.ClauseFrontierForest.RawWork
