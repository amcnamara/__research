import PhysicalPnp.ClauseOverlapCube
import PhysicalPnp.ClauseCoverSearch
import Mathlib.Logic.Equiv.Fin.Basic

/-! Private positive triples precede the signed eight-row cube. Either sign
program has exactly the same literal addresses. Each filler can be satisfied
independently of the three bits that decide the cube. -/
namespace PhysicalPnp.ClauseCoverSearchOrder
open Std.Sat (CNF)
open LocalReferenceSpin (Formula)

def siteCount (k : ℕ) := (k+1)*3

def place (g : Fin (k+1)) : Fin 3 ↪ Fin (siteCount k) :=
  ⟨fun j=>finProdFinEquiv (g,j),fun _ _ h=>congrArg Prod.snd (finProdFinEquiv.injective h)⟩

def triple (g : Fin (k+1)) : CNF.Clause (Fin (siteCount k)) := List.ofFn (fun j : Fin 3=>(place g j,true))

def fillers (k : ℕ) : Formula (siteCount k) := (List.finRange k).map (fun i=>triple i.succ)
def core (k : ℕ) (spare : Bool) : Formula (siteCount k) := (ClauseOverlapCube.formula spare).relabel (place 0)
def formula (k : ℕ) (spare : Bool) : Formula (siteCount k) := fillers k ++ core k spare
def word (k : ℕ) (spare : Bool) := HistoryCNF.serialize (formula k spare)

theorem triple_mem (g : Fin (k+1)) (v : Fin (siteCount k)) :
    v∈(triple g).map Prod.fst ↔ ∃j : Fin 3,place g j=v := by
  rw [triple,List.map_ofFn,List.mem_ofFn]
  rfl

theorem place_eq {g h : Fin (k+1)} {i j : Fin 3} (same : place g i=place h j) : g=h ∧ i=j :=
  Prod.mk.inj (finProdFinEquiv.injective same)

theorem triple_injective (k : ℕ) : Function.Injective (@triple k) := by
  intro g h eq
  have member : place g 0∈(triple h).map Prod.fst := eq ▸ (triple_mem ..).mpr ⟨0,rfl⟩
  obtain ⟨j,same⟩ := (triple_mem ..).mp member
  exact (place_eq same).1.symm

theorem core_shape (k : ℕ) (spare : Bool) :
    (core k spare).map (List.map Prod.fst)=List.replicate 8 [(place (0 : Fin (k+1))) 0,place 0 1,place 0 2] := by
  have names (c : CNF.Clause (Fin 3)) : (c.relabel (place (0 : Fin (k+1)))).map Prod.fst=
      (c.map Prod.fst).map (place (0 : Fin (k+1))) := by simp [CNF.Clause.relabel,List.map_map,Function.comp_def]
  change ((ClauseOverlapCube.formula spare).map (CNF.Clause.relabel (place (0 : Fin (k+1))))).map (List.map Prod.fst)=_
  rw [List.map_map]
  simp only [Function.comp_def,names]
  change ((ClauseOverlapCube.formula spare).map (List.map (place (0 : Fin (k+1))) ∘ List.map Prod.fst))=_
  rw [←List.map_map,ClauseOverlapCube.shape]
  simp

theorem family_models (k : ℕ) (spare : Bool) : (∃x,(formula k spare).eval x=true) ↔ spare=true := by
  constructor
  · rintro ⟨x,hit⟩
    simp only [formula,CNF.eval_append,Bool.and_eq_true,core,CNF.eval_relabel] at hit
    exact ((ClauseOverlapCube.unique ..).mp hit.2).1
  · intro yes
    let x (v : Fin (siteCount k)) :=
      let address : Fin (k+1)×Fin 3 := finProdFinEquiv.symm v
      if address.1=0 then ClauseOverlapCube.row 2 address.2 else true
    have atSite (g : Fin (k+1)) (j : Fin 3) : x (place g j)=if g=0 then ClauseOverlapCube.row 2 j else true := by
      change (if (finProdFinEquiv.symm (finProdFinEquiv (g,j))).1=0 then
        ClauseOverlapCube.row 2 (finProdFinEquiv.symm (finProdFinEquiv (g,j))).2 else true)=_
      rw [Equiv.symm_apply_apply]
    have filled : (fillers k).eval x=true := by
      apply List.all_eq_true.mpr
      rintro _ member
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
      apply List.any_eq_true.mpr
      exact ⟨(place i.succ 0,true),List.mem_ofFn.mpr ⟨0,rfl⟩,by simp [atSite]⟩
    have atZero : x ∘ place (0 : Fin (k+1))=ClauseOverlapCube.row 2 := by funext j; simp [atSite]
    refine ⟨x,?_⟩
    simp only [formula,CNF.eval_append,filled,Bool.true_and,core,CNF.eval_relabel,atZero]
    exact (ClauseOverlapCube.unique ..).mpr ⟨yes,rfl⟩

theorem raw_decision (k : ℕ) (spare : Bool) : HistoryCNF.BinarySAT (word k spare) ↔ spare=true :=
  (HistoryCNF.serialize_sat_iff _).trans (family_models k spare)

theorem shape (k : ℕ) :
    (formula k true).map (List.map Prod.fst)=(formula k false).map (List.map Prod.fst) := by
  simp [formula,core_shape]

theorem widths (k : ℕ) (spare : Bool) (c : CNF.Clause (Fin (siteCount k))) (hc : c∈formula k spare) : c.length=3 := by
  rcases List.mem_append.mp hc with mf|mc
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp mf
    simp [triple]
  · have mem := List.mem_map_of_mem (f:=List.map Prod.fst) mc
    rw [core_shape] at mem
    have same := (List.mem_replicate.mp mem).2
    simpa using congrArg List.length same

theorem clause_count (k : ℕ) (spare : Bool) : (formula k spare).length=k+8 := by
  simp [formula,fillers,core,CNF.relabel,ClauseOverlapCube.formula]

theorem file_bits (k : ℕ) (spare : Bool) :
    (word k spare).length≤1+(2*(siteCount k).size+3)*(4*(k+8)) := by
  have bound := HistoryCNF.serialize_length (formula k spare)
  have same : (formula k spare).map (fun c=>1+c.length)=(formula k spare).map (fun _=>4) :=
    List.map_congr_left (fun c hc=>by rw [widths k spare c hc])
  simpa [word,LocalCNF.records,same,clause_count,Nat.mul_comm] using bound

end PhysicalPnp.ClauseCoverSearchOrder
