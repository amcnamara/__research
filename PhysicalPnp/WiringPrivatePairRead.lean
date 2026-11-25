import PhysicalPnp.WiringPrivatePairMinor
import PhysicalPnp.WiringResidueShape

/-! One canonical extraction pass on the observed raw rows. Three consecutive
junctions propose a link using their present names; every proposal must pass
the unordered incidence test before any model equivalence is used. -/
namespace PhysicalPnp.WiringPrivatePair

open Std.Sat (CNF)
open SharingCircle (Triple Order)
open WiringResidue (Wiring formula move hits)

def rename (f : V→T) (W : Wiring V) := W.map (move f)
def Link.image (f : V→T) (l : Link V) : Link T := ⟨f l.keep,f l.other,f l.u,f l.v⟩

private theorem sites_map (f : V→T) (t : Triple V) : (move f t).sites=t.sites.map f := rfl
private theorem same_map (f : V→T) (inj : Function.Injective f) (t s : Triple V) :
    Same (move f t) (move f s) ↔ Same t s := by simp only [Same,sites_map,List.map_perm_map_iff inj]

private theorem other_map (f : V→T) (inj : Function.Injective f) (l : Link V) (t : Triple V) :
    Other (l.image f) (move f t) ↔ Other l t := by
  change (¬Same (move f t) (move f (l.row l.keep)) ∧ ¬Same (move f t) (move f (l.row l.other))) ↔ _
  simp only [same_map f inj];rfl

private theorem exact_map [DecidableEq V] [DecidableEq T] (f : V→T) (inj : Function.Injective f)
    (W : Wiring V) (l : Link V) (h : Exact W l) : Exact (rename f W) (l.image f) := by
  obtain ⟨⟨distinct,⟨t,ht,h₁⟩,⟨s,hs,h₂⟩,privateSites⟩,countU,countV⟩:=h
  refine ⟨⟨by simpa [Link.image,Distinct,inj.eq_iff] using distinct,⟨_,List.mem_map_of_mem ht,(same_map f inj ..).mpr h₁⟩,
    ⟨_,List.mem_map_of_mem hs,(same_map f inj ..).mpr h₂⟩,?_⟩,(WiringResidue.lift_hits f inj W l.u).trans countU,
    (WiringResidue.lift_hits f inj W l.v).trans countV⟩
  rintro _ mem other
  obtain ⟨t',part,rfl⟩:=List.mem_map.mp mem
  have ok := privateSites t' part ((other_map f inj l t').mp other)
  simpa only [sites_map,Link.image,List.mem_map_of_injective inj] using ok

private theorem commute [DecidableEq V] [DecidableEq T] (f : V→T) (inj : Function.Injective f)
    (l : Link V) (i : V) : mergeName (l.image f) (f i)=f (mergeName l i) := by
  by_cases eq:i=l.other <;> simp [Link.image,mergeName,inj.eq_iff,eq]

private theorem residual_map [DecidableEq V] [DecidableEq T] (f : V→T) (inj : Function.Injective f)
    (W : Wiring V) (l : Link V) : residual (rename f W) (l.image f)=rename f (residual W l) := by
  induction W with
  | nil=>rfl
  | cons t W ih=>
    have row : move (mergeName (l.image f)) (move f t)=move f (move (mergeName l) t) := by
      simp [move,commute f inj]
    by_cases keep:Other l t <;> simp_all [rename,residual,other_map f inj]

private theorem checked_map [DecidableEq V] [DecidableEq T] (f : V→T) (inj : Function.Injective f)
    (W R : Wiring V) (ls : List (Link V)) (got : Circle.checked W ls=some R) :
    Circle.checked (rename f W) (ls.map (Link.image f))=some (rename f R) := by
  induction ls generalizing W with
  | nil=>obtain rfl : W=R := Option.some.inj got;rfl
  | cons l ls ih=>
    by_cases h:Exact W l
    · rw [Circle.checked,if_pos h] at got
      rw [List.map_cons,Circle.checked,if_pos (exact_map f inj W l h),residual_map f inj]
      exact ih _ got
    · simp [Circle.checked,h] at got

def proposals : Wiring V → Option (List (Link V))
  | []=>some []
  | _::a::b::ws=>(proposals ws).map (fun ls=>⟨a.a,b.a,a.b,a.c⟩::ls)
  | _=>none

def extract (w : Word) : Option (Wiring ℕ) := do
  let F ← HistoryCNF.parse w
  let W ← WiringTernary.parseRows F
  let ls ← proposals W
  Circle.checked W ls

private theorem checked_sat [DecidableEq V] (W R : Wiring V) (ls : List (Link V))
    (got : Circle.checked W ls=some R) : (∃x,(formula W).eval x=true) ↔ ∃x,(formula R).eval x=true := by
  induction ls generalizing W with
  | nil=>obtain rfl : W=R := Option.some.inj got;rfl
  | cons l ls ih=>
    by_cases ok : Exact W l
    · rw [Circle.checked,if_pos ok] at got
      exact (sat_iff W l ok.1).trans (ih _ got)
    · simp [Circle.checked,ok] at got

theorem extract_sound (w : Word) (R : Wiring ℕ) (hit : extract w=some R) :
    HistoryCNF.BinarySAT w ↔ ∃x,(formula R).eval x=true := by
  cases hF:HistoryCNF.parse w with
  | none=>simp [extract,hF] at hit
  | some F=>
    cases hw:WiringTernary.parseRows F with
    | none=>simp [extract,hF,hw] at hit
    | some W=>
      cases hl:proposals W with
      | none=>simp [extract,hF,hw,hl] at hit
      | some ls=>
        have valid : Circle.checked W ls=some R := by simpa [extract,hF,hw,hl] using hit
        rw [HistoryCNF.BinarySAT,hF]
        simpa only [Option.some.injEq,exists_eq_left',WiringTernary.parseRows_eq _ _ hw] using checked_sat W R ls valid

private theorem formula_map (f : V→T) (W : Wiring V) : formula (rename f W)=(formula W).relabel f := by
  unfold formula rename CNF.relabel
  rw [List.map_flatMap,List.flatMap_map]
  rfl

private theorem proposed (e σ : Order n) (f : SharingCircle.Site n→T) :
    proposals (rename f (Circle.stage ∅ e σ))=some ((List.finRange n).map (fun i=>(Circle.lock i).image f)) := by
  have scan (ids : List (Fin n)) :
      proposals (rename f (ids.flatMap (Circle.rows ∅ e σ)))=some (ids.map (fun i=>(Circle.lock i).image f)) := by
    induction ids with
    | nil=>rfl
    | cons i is ih=>change (proposals (rename f (is.flatMap (Circle.rows ∅ e σ)))).map _=_;rw [ih];rfl
  exact scan _

theorem extract_presented (e σ : Order n) (name : SharingCircle.Site n→ℕ) (inj : Function.Injective name)
    (w : Word) (parsed : HistoryCNF.parse w=some ((SharingCircle.formula e σ).relabel name)) :
    extract w=some (rename (name ∘ SharingCircle.data) (Circle.core e σ)) := by
  have shape := formula_map name (Circle.stage ∅ e σ)
  rw [Circle.initial_formula] at shape
  have accepted := checked_map name inj _ _ _ (Circle.all_steps e σ)
  simp only [List.map_map,Function.comp_def] at accepted
  rw [←shape] at parsed
  unfold extract;rw [parsed]
  change (WiringTernary.parseRows (formula (rename name (Circle.stage ∅ e σ)))).bind _=_
  rw [WiringTernary.parse_formula]
  change (proposals (rename name (Circle.stage ∅ e σ))).bind _=_
  rw [proposed]
  change Circle.checked _ _=_
  simpa only [rename,List.map_map,Function.comp_def,move] using accepted

theorem extract_word (e σ : Order n) : extract (SharingCircle.word e σ)=
    some (rename Minor.name (Circle.core e σ)) := by
  apply extract_presented e σ WiringIncidence.varName (fun _ _ h=>finProdFinEquiv.injective (Fin.ext h))
  simp only [SharingCircle.word,HistoryCNF.parse_serialize,SharingCircle.coded,CNF.relabel_relabel];rfl

/-- The public file alone produces a decision-equivalent residual with
one remaining junction per data station and a square incidence minor. -/
theorem six_lane (j : ℕ) (b : Bool) :
    ∃ R, extract (WiringCrossingDefect.file j b)=some R ∧ R.length=WiringCrossingDefect.cells j*6 ∧
      (HistoryCNF.BinarySAT (WiringCrossingDefect.file j b) ↔ ∃x,(formula R).eval x=true) ∧
      Nonempty (WiringIncidence.Rectangle (formula R) (WiringCrossingDefect.side j) (WiringCrossingDefect.side j)) := by
  let n:=WiringCrossingDefect.cells j*6
  let e:=SharingCircle.rot n
  let σ:=WiringCrossingDefect.program j b
  let R:=rename Minor.name (Circle.core e σ)
  have got : extract (WiringCrossingDefect.file j b)=some R := extract_word e σ
  exact ⟨R,got,by simp [R,rename,Circle.core,n],extract_sound _ R got,⟨Minor.residual_square j b⟩⟩

end PhysicalPnp.WiringPrivatePair
