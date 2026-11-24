import PhysicalPnp.ClauseCoverSearchOrderFamily
import PhysicalPnp.ClauseCoverSearchMatching
import PhysicalPnp.ClauseOccurrenceQuotientPacking

/-! Each extra block must use both Boolean values. Two ordinary implications
also tie its first value to the first core variable. Every variable occurs
with both signs and every variable can reach the core in two co-occurrences. -/
namespace PhysicalPnp.ClauseMixedCover

open Std.Sat (CNF)
open LocalReferenceSpin (Formula)
open ClauseCoverSearchOrder (siteCount place core)
open ClauseOccurrenceCycle (implication)

def hub (k : ℕ) : Fin (siteCount k) := place (0 : Fin (k+1)) 0

def uniform (g : Fin (k+1)) (b : Bool) : CNF.Clause (Fin (siteCount k)) := List.ofFn fun j=>(place g j,b)

def block (g : Fin (k+1)) : Formula (siteCount k) :=
  [uniform g true,uniform g false,implication (place g 0) (hub k),implication (hub k) (place g 0)]

def formula (k : ℕ) (yes : Bool) : Formula (siteCount k) :=
  (List.finRange k).flatMap (fun i=>block i.succ) ++ core k yes

def word (k : ℕ) (yes : Bool) := HistoryCNF.serialize (formula k yes)

theorem clause_count (k : ℕ) (yes : Bool) : (formula k yes).length=4*k+8 := by
  simp [formula,block,core,CNF.relabel,ClauseOverlapCube.formula,List.length_flatMap,Nat.mul_comm]

theorem matched_shape (k : ℕ) :
    (formula k true).map (List.map Prod.fst)=(formula k false).map (List.map Prod.fst) := by
  simp [formula,ClauseCoverSearchOrder.core_shape]

theorem block_mem (k : ℕ) (yes : Bool) (i : Fin k) {c} (hc : c∈block i.succ) : c∈formula k yes :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,by simp,hc⟩)

private theorem base_rows : ∀yes b,(List.ofFn (fun i : Fin 3=>(i,b)))∈ClauseOverlapCube.formula yes := by
  decide +kernel

theorem uniform_mem (k : ℕ) (yes : Bool) (g : Fin (k+1)) (b : Bool) : uniform g b∈formula k yes := by
  refine Fin.cases ?_ (fun i=>?_) g
  · apply List.mem_append_right
    have eq : CNF.Clause.relabel (place (0 : Fin (k+1))) (List.ofFn (fun i : Fin 3=>(i,b)))=uniform 0 b := by
      simp [uniform,CNF.Clause.relabel,List.map_ofFn]
    exact eq ▸ List.mem_map.mpr ⟨_,base_rows yes b,rfl⟩
  · apply block_mem _ _ i
    cases b <;> simp [block]

theorem address (v : Fin (siteCount k)) : ∃g j,place g j=v := by
  obtain ⟨⟨g,j⟩,h⟩ := finProdFinEquiv.surjective v
  exact ⟨g,j,h⟩

theorem mixed (k : ℕ) (yes : Bool) (v : Fin (siteCount k)) (b : Bool) : ∃c∈formula k yes,(v,b)∈c := by
  obtain ⟨g,j,rfl⟩ := address v
  exact ⟨_,uniform_mem k yes g b,List.mem_ofFn.mpr ⟨j,rfl⟩⟩

theorem full (k : ℕ) (yes : Bool) : ClauseOccurrenceQuotient.Full (formula k yes) := by
  intro v
  obtain ⟨c,hc,hl⟩ := mixed k yes v true
  exact ⟨c,hc,List.mem_map_of_mem hl⟩

theorem uniform_eval (g : Fin (k+1)) (b : Bool) (x : Fin (siteCount k)→Bool) :
    (uniform g b).eval x=true ↔ ∃j,x (place g j)=b := by
  change ((List.ofFn (fun j : Fin 3=>(place g j,b))).any (fun l=>x l.1==l.2)=true) ↔ _
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,member,h⟩
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp member
    exact ⟨j,beq_iff_eq.mp h⟩
  · rintro ⟨j,h⟩
    exact ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,beq_iff_eq.mpr h⟩

theorem block_eval (g : Fin (k+1)) (x : Fin (siteCount k)→Bool) : (block g).eval x=true ↔
    (∃j,x (place g j)=true) ∧ (∃j,x (place g j)=false) ∧ x (place g 0)=x (hub k) := by
  have links : (implication (place g 0) (hub k)).eval x=true ∧ (implication (hub k) (place g 0)).eval x=true ↔
      x (place g 0)=x (hub k) := by
    cases a : x (place g 0) <;> cases b : x (hub k) <;> simp [implication,CNF.Clause.eval,a,b]
  simp only [block,CNF.eval,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,uniform_eval,links]

/-- On each new block copy the core bit, complement it on the next site,
and freely choose the final site. -/
def lift (k : ℕ) (x : Fin 3→Bool) (tail : Fin (k+1)→Bool) (v : Fin (siteCount k)) : Bool :=
  let s : Fin (k+1) × Fin 3 := finProdFinEquiv.symm v
  if s.1=0 then x s.2 else if s.2=0 then x 0 else if s.2=1 then !(x 0) else tail s.1

theorem at_site (x : Fin 3→Bool) (tail : Fin (k+1)→Bool) (g : Fin (k+1)) (j : Fin 3) :
    lift k x tail (place g j)=(if g=0 then x j else if j=0 then x 0 else if j=1 then !(x 0) else tail g) := by
  simp [lift,place]

theorem lift_eval (k : ℕ) (yes : Bool) (x : Fin 3→Bool) (tail : Fin (k+1)→Bool) :
    (formula k yes).eval (lift k x tail)=(ClauseOverlapCube.formula yes).eval x := by
  have posneg (i : Fin k) : (block i.succ).eval (lift k x tail)=true := by
    apply (block_eval ..).mpr
    have a : lift k x tail (place i.succ 0)=x 0 := by simp [at_site]
    have b : lift k x tail (place i.succ 1)= !(x 0) := by simp [at_site]
    have eq : lift k x tail (place i.succ 0)=lift k x tail (hub k) := by simp [hub,at_site]
    cases s : x 0 with
    | false => exact ⟨⟨1,by simp [b,s]⟩,⟨0,a.trans s⟩,eq⟩
    | true => exact ⟨⟨0,a.trans s⟩,⟨1,by simp [b,s]⟩,eq⟩
  have fill : ((List.finRange k).flatMap (fun i=>block i.succ)).all (CNF.Clause.eval (lift k x tail))=true := by
    apply List.all_eq_true.mpr
    intro c hc
    obtain ⟨i,_,mc⟩ := List.mem_flatMap.mp hc
    exact List.all_eq_true.mp (posneg i) c mc
  have coreBits : (lift k x tail) ∘ place (0 : Fin (k+1))=x := by funext j; simp [at_site]
  simp only [formula,CNF.eval_append,core,CNF.eval_relabel,coreBits]
  change (_ && _) = _
  rw [show CNF.eval (lift k x tail) ((List.finRange k).flatMap (fun i=>block i.succ))=true from fill,Bool.true_and]

theorem models (k : ℕ) (yes : Bool) : (∃x,(formula k yes).eval x=true) ↔ yes=true := by
  constructor
  · rintro ⟨x,h⟩
    simp only [formula,CNF.eval_append,Bool.and_eq_true,core,CNF.eval_relabel] at h
    exact ((ClauseOverlapCube.unique ..).mp h.2).1
  · intro good
    exact ⟨_,(lift_eval k yes (ClauseOverlapCube.row 2) (fun _=>false)).trans
      ((ClauseOverlapCube.unique ..).mpr ⟨good,rfl⟩)⟩

def CoRead (F : Formula n) (i j : Fin n) := ∃c∈F,i∈c.map Prod.fst ∧ j∈c.map Prod.fst

theorem two_hops (k : ℕ) (yes : Bool) (v : Fin (siteCount k)) :
    ∃i,CoRead (formula k yes) v i ∧ CoRead (formula k yes) i (hub k) := by
  obtain ⟨g,j,rfl⟩ := address v
  have group (h : Fin (k+1)) (s t : Fin 3) : CoRead (formula k yes) (place h s) (place h t) :=
    ⟨_,uniform_mem k yes h true,List.mem_map_of_mem (List.mem_ofFn.mpr ⟨s,rfl⟩ : (place h s,true)∈uniform h true),
      List.mem_map_of_mem (List.mem_ofFn.mpr ⟨t,rfl⟩ : (place h t,true)∈uniform h true)⟩
  refine ⟨place g 0,group g j 0,?_⟩
  refine Fin.cases (group 0 0 0) (fun i=>?_) g
  exact ⟨_,block_mem k yes i (c:=implication (place i.succ 0) (hub k)) (by simp [block]),
    by simp [implication],by simp [implication]⟩

theorem connected (k : ℕ) (yes : Bool) (u v : Fin (siteCount k)) :
    Relation.EqvGen (CoRead (formula k yes)) u v := by
  have toHub (a) : Relation.EqvGen (CoRead (formula k yes)) a (hub k) := by
    obtain ⟨i,h,j⟩ := two_hops k yes a
    exact .trans _ _ _ (.rel _ _ h) (.rel _ _ j)
  exact .trans _ _ _ (toHub u) (.symm _ _ (toHub v))

end PhysicalPnp.ClauseMixedCover
