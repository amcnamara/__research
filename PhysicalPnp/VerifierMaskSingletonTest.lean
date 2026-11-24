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

end PhysicalPnp.VerifierMaskSingletonTest
