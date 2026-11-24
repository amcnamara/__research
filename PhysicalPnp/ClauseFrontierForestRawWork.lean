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

end PhysicalPnp.ClauseFrontierForest.RawWork
