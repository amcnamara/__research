import PhysicalPnp.VerifierMaskRigidityUnion
import PhysicalPnp.VerifierMaskBoundedRepair
import PhysicalPnp.ClauseLocalBlocksParse

/-! Decide whether a raw file has exactly one accepting private mask.
The final checks inspect true occurrences and forced variable names on the
original rows. The work model counts parsed-name comparisons and list visits. -/
namespace PhysicalPnp.VerifierMaskSingletonTest

open Std.Sat VerifierMaskPropagation
open private unit_mem models lift_model name_iff from PhysicalPnp.VerifierMaskPropagation
open private compatible_residual from PhysicalPnp.VerifierMaskBoundedRepair

private theorem unit_iff {F : CNF ℕ} {l : Lit} (pick : firstUnit F=some l) (u : ℕ→Bool) :
    F.eval u=true ↔ u l.1=l.2 ∧ (residual F l).eval u=true := by
  constructor
  · intro sat
    obtain ⟨k,hk,hit⟩:=(models ..).mp sat [l] (unit_mem pick)
    have eq : k=l:=by simpa using hk
    subst k
    exact ⟨hit,compatible_residual F l u sat hit⟩
  · rintro ⟨hit,tail⟩
    have eq : (fun i=>if i=l.1 then l.2 else u i)=u := by
      funext i; split <;> simp_all
    simpa only [eq] using lift_model tail

/-- A complete successful run describes its whole set of models: every
chosen value is forced, and every assignment of the remaining names works. -/
theorem propagation_iff {F : CNF ℕ} {ls : List Lit} {t : ℕ} (done_ : propagate t F=some ls) (u : ℕ→Bool) :
    F.eval u=true ↔ ∀l∈ls,u l.1=l.2 := by
  induction t generalizing F ls with
  | zero =>
    cases F <;> simp_all [propagate,CNF.eval]
  | succ t ih =>
    cases F with
    | nil => simp_all [propagate,CNF.eval]
    | cons c cs =>
      cases pick : firstUnit (c::cs) with
      | none=>simp [propagate,pick] at done_
      | some l =>
        cases rec_ : propagate t (residual (c::cs) l) with
        | none=>simp [propagate,pick,rec_] at done_
        | some tail =>
          have eq : l::tail=ls:=by simpa [propagate,pick,rec_] using done_
          subst ls
          rw [unit_iff pick,ih rec_]
          simp

def seen (ls : List Lit) (i : ℕ) : Bool := ls.any (fun l=>l.1==i)

def finalCheck (F : CNF ℕ) (ls : List Lit) : Bool := F.all (fun c=>
  (c.countP (fun l=>valuation ls l.1 == l.2) == 1) && c.all (fun l=>seen ls l.1))

private theorem final_iff (F : CNF ℕ) (ls : List Lit) : finalCheck F ls=true ↔
    (∀c∈F,c.countP (fun l=>valuation ls l.1 == l.2)=1) ∧
    (∀i∈SpectralRawFormula.names F,∃l∈ls,l.1=i) := by
  simp only [finalCheck,List.all_eq_true,Bool.and_eq_true,beq_iff_eq,seen,List.any_eq_true]
  constructor
  · intro h
    refine ⟨fun c hc=>(h c hc).1,fun i hi=>?_⟩
    obtain ⟨c,hc,b,hb⟩:=(name_iff F i).mp hi
    exact (h c hc).2 (i,b) hb
  · rintro ⟨one,known⟩ c hc
    exact ⟨one c hc,fun l hl=>known _ (SpectralRawFormula.member _ _ _ hc hl)⟩

def test (x : Word) : Bool := match HistoryCNF.parse x with
  | none=>false
  | some F=>match solve F with | none=>false | some ls=>finalCheck F ls

private theorem forced_covered {F : CNF ℕ} {ls : List Lit} (done_ : solve F=some ls)
    (unique : ∀u,F.eval u=true → ∀ i∈SpectralRawFormula.names F,u i=valuation ls i) :
    ∀i∈SpectralRawFormula.names F,∃l∈ls,l.1=i := by
  intro i mem
  by_contra! absent
  let u:=Function.update (valuation ls) i (!(valuation ls i))
  have ok : F.eval u=true := (propagation_iff done_ u).mpr (fun l hl=>by
    simpa [u,Function.update_of_ne (absent l hl)] using ((propagation_iff done_ _).mp (sound done_)) l hl)
  have wrong:=unique u ok i mem
  simp [u] at wrong

theorem test_iff (x : Word) : test x=true ↔ Nat.card (VerifierProjectionLine.Fiber x true)=1 := by
  cases parsed : HistoryCNF.parse x with
  | none =>
    simp only [test,parsed,Bool.false_eq_true,false_iff]
    intro h
    obtain ⟨F,hF,_⟩:=VerifierMaskSingletonReader.parsed_of_positive x (by omega)
    rw [parsed] at hF
    contradiction
  | some F =>
    constructor
    · intro accepted
      cases done_ : solve F with
      | none=>simp [test,parsed,done_] at accepted
      | some ls=>
        have h : finalCheck F ls=true:=by simpa [test,parsed,done_] using accepted
        obtain ⟨one,known⟩:=(final_iff _ _).mp h
        have sat:=sound done_
        refine (VerifierMaskRigidity.singleton_iff _ _ parsed).mpr ⟨_,sat,one,?_⟩
        intro u hu i hi
        obtain ⟨l,hl,eq⟩:=known i hi
        rw [←eq]
        have first:=((propagation_iff done_ _).mp sat) l hl
        have second:=((propagation_iff done_ u).mp hu) l hl
        exact first.trans second.symm
    · intro one
      obtain ⟨⟨v,hv⟩,rows,unique⟩:=VerifierMaskRigidity.singleton x F parsed one
      obtain ⟨ls,done_,sat⟩:=solves_rigid (v:=v) ⟨rows v hv,fun u hu=>unique u v hu hv⟩
      simp only [test,parsed,done_]
      exact (final_iff F ls).mpr ⟨rows _ sat,forced_covered done_ (fun u hu=>unique u _ hu sat)⟩

private theorem length_bound {F : CNF ℕ} {ls : List Lit} {t : ℕ} (done_ : propagate t F=some ls) :
    ls.length≤t := by
  induction t generalizing F ls with
  | zero => cases F <;> simp_all [propagate]
  | succ t ih =>
    cases F with
    | nil=>simp_all [propagate]
    | cons c cs=>
      cases pick : firstUnit (c::cs) with
      | none=>simp [propagate,pick] at done_
      | some l=>
        cases rec_ : propagate t (residual (c::cs) l) with
        | none=>simp [propagate,pick,rec_] at done_
        | some tail=>
          have eq : l::tail=ls:=by simpa [propagate,pick,rec_] using done_
          exact eq ▸ Nat.succ_le_succ (ih rec_)

open ClauseEnergyPolynomial (Meter)

private def findValue (i : ℕ) : List Lit→Meter (Option Bool)
  | []=>⟨none,1⟩
  | l::ls=>if i=l.1 then ⟨some l.2,1⟩ else
      let t:=findValue i ls; ⟨t.value,t.work+1⟩

private theorem find_eq (ls : List Lit) (i : ℕ) :
    ((findValue i ls).value.getD false=valuation ls i) ∧ ((findValue i ls).value.isSome=seen ls i) ∧
      (findValue i ls).work≤ls.length+1 := by
  induction ls with
  | nil=>simp [findValue,valuation,seen]
  | cons l ls ih=>
    by_cases h : i=l.1
    · simp [findValue,valuation,seen,h]
    · simp [findValue,valuation,seen,ih.1,ih.2.1,h,Ne.symm h]
      exact ih.2.2

private def scanRow (ls : List Lit) : CNF.Clause ℕ→Meter (ℕ×Bool)
  | []=>⟨(0,true),1⟩
  | l::c=>
    let p:=findValue l.1 ls
    let r:=scanRow ls c
    ⟨(r.value.1+(if p.value.getD false == l.2 then 1 else 0),p.value.isSome && r.value.2),p.work+r.work+4⟩

private theorem scan_row (ls : List Lit) (c : CNF.Clause ℕ) :
    (scanRow ls c).value=(c.countP (fun l=>valuation ls l.1 == l.2),c.all (fun l=>seen ls l.1)) ∧
      (scanRow ls c).work≤(ls.length+5)*c.length+1 := by
  induction c with
  | nil=>simp [scanRow]
  | cons l c ih=>
    obtain ⟨v,s,h⟩:=find_eq ls l.1
    refine ⟨by simp [scanRow,ih.1,v,s,List.countP_cons],?_⟩
    simp only [scanRow,List.length_cons,Nat.mul_succ]
    omega

private def scanRows (ls : List Lit) : CNF ℕ→Meter Bool
  | []=>⟨true,1⟩
  | c::cs=>
    let r:=scanRow ls c
    let t:=scanRows ls cs
    ⟨(r.value.1==1 && r.value.2) && t.value,r.work+t.work+2⟩

private theorem scan_rows (ls : List Lit) (F : CNF ℕ) :
    (scanRows ls F).value=finalCheck F ls ∧
      (scanRows ls F).work≤(ls.length+5)*literals F+3*F.length+1 := by
  induction F with
  | nil => simp [scanRows,finalCheck,literals]
  | cons c cs ih=>
    obtain ⟨row,h⟩:=scan_row ls c
    refine ⟨by simp [scanRows,finalCheck,row,ih.1],?_⟩
    change (scanRow ls c).work+(scanRows ls cs).work+2≤(ls.length+5)*(c.length+literals cs)+3*(cs.length+1)+1
    rw [Nat.mul_add,Nat.mul_succ]
    omega

/-- The parsed-name comparisons for propagation are charged by its visits
recurrence. The last pass looks up each occurrence once and checks both its
truth value and its presence among the forced names. -/
def report (x : Word) : Meter Bool :=
  let r:=ClauseLocalBlocks.parseNames x
  match r.value with
  | none=>⟨false,r.work+1⟩
  | some F=>
    let work:=r.work+visits F.length F+2
    match solve F with
    | none=>⟨false,work⟩
    | some ls=>let scan:=scanRows ls F; ⟨scan.value,work+scan.work⟩

theorem report_value (x : Word) : (report x).value=test x := by
  cases hp : HistoryCNF.parse x with
  | none=>simp [report,test,ClauseLocalBlocks.parseNames_value,hp]
  | some F=>
    cases hs : solve F <;> simp [report,test,ClauseLocalBlocks.parseNames_value,hp,hs,scan_rows]

def budget (L : ℕ) := 18*(L+1)^3+14*(L+1)^2+3

theorem report_work (x : Word) : (report x).work≤budget x.length := by
  have parsed:=ClauseLocalBlocks.parseNames_work x
  cases hp : HistoryCNF.parse x with
  | none=>simp only [report,ClauseLocalBlocks.parseNames_value,hp,budget]; omega
  | some F=>
    have visits_:=raw_visits hp
    have raw:=(SpectralRawFormula.parse_budget x (SpectralRawFormula.pack F) (by simp [SpectralRawFormula.parse,hp])).2
    rw [SpectralRawFormula.clause_shape] at raw
    change 1+2*(List.map _ F).length+3*literals F≤x.length at raw
    rw [List.length_map] at raw
    have p : (x.length+1)*(3*(x.length+1)+2*x.length)≤5*(x.length+1)^2 := by nlinarith
    cases hs : solve F with
    | none=>simp only [report,ClauseLocalBlocks.parseNames_value,hp,hs,budget]; omega
    | some ls=>
      have len:=length_bound hs
      have scan:=(scan_rows ls F).2
      have mul_ : (ls.length+5)*literals F≤(x.length+5)*x.length := Nat.mul_le_mul (by omega) (by omega)
      have q : (x.length+5)*x.length+3*x.length+1≤9*(x.length+1)^2 := by nlinarith
      simp only [report,ClauseLocalBlocks.parseNames_value,hp,hs,budget]
      omega

end PhysicalPnp.VerifierMaskSingletonTest
