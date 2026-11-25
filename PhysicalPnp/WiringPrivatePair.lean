import PhysicalPnp.WiringTernaryRead
import Mathlib.Data.List.Permutation

/-! Eliminate two positive exact-one junctions sharing two private names.
The search checks the observed names and all six orders of each row.
Duplicating either matched junction adds no restriction. -/
namespace PhysicalPnp.WiringPrivatePair

open SharingCircle (Triple)
open WiringResidue (Wiring formula move)

structure Link (V : Type) where
  keep : V
  other : V
  u : V
  v : V
  deriving DecidableEq, Repr

def Link.row (l : Link V) (a : V) : Triple V := ⟨a,l.u,l.v⟩
def Same (p q : Triple V) := p.sites.Perm q.sites
instance [DecidableEq V] (p q : Triple V) : Decidable (Same p q) := by unfold Same;infer_instance

theorem same_holds (p q : Triple V) (x : V→Bool) (eq : Same p q) : p.Holds x ↔ q.Holds x := by
  have tally := (eq.map (fun i=>(x i).toNat)).sum_eq
  simp only [Triple.sites,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,←add_assoc] at tally
  unfold Triple.Holds;rw [tally]

def Other (l : Link V) (t : Triple V) : Prop := ¬Same t (l.row l.keep) ∧ ¬Same t (l.row l.other)
instance [DecidableEq V] (l : Link V) (t : Triple V) : Decidable (Other l t) := by unfold Other;infer_instance

def Distinct (l : Link V) : Prop := l.keep≠l.other ∧ l.keep≠l.u ∧ l.keep≠l.v ∧
  l.other≠l.u ∧ l.other≠l.v ∧ l.u≠l.v

def Eligible (W : Wiring V) (l : Link V) : Prop :=
  Distinct l ∧ (∃t∈W,Same t (l.row l.keep)) ∧ (∃t∈W,Same t (l.row l.other)) ∧
  ∀t∈W, Other l t → l.u∉t.sites ∧ l.v∉t.sites

instance [DecidableEq V] (W : Wiring V) (l : Link V) : Decidable (Eligible W l) := by
  unfold Eligible Distinct;infer_instance

def mergeName [DecidableEq V] (l : Link V) (i : V) := if i=l.other then l.keep else i

def residual [DecidableEq V] (W : Wiring V) (l : Link V) : Wiring V :=
  (W.filter (fun t=>decide (Other l t))).map (move (mergeName l))

def extend [DecidableEq V] (l : Link V) (x : V→Bool) (i : V) : Bool :=
  if i=l.u then !(x l.keep) else if i=l.v then false else x (mergeName l i)

theorem local_count (head : Bool) : (Finset.univ.filter
    (fun p : Bool×Bool=>head.toNat+p.1.toNat+p.2.toNat=1)).card=if head then 1 else 2 := by
  cases head <;> decide

theorem agrees (W : Wiring V) (l : Link V) (ok : Eligible W l) (x : V→Bool)
    (model : (formula W).eval x=true) : x l.other=x l.keep := by
  obtain ⟨_,⟨t,ht,h₁⟩,⟨s,hs,h₂⟩,_⟩:=ok
  have left := (same_holds _ _ x h₁).mp ((WiringResidue.checks ..).mp model t ht)
  have right := (same_holds _ _ x h₂).mp ((WiringResidue.checks ..).mp model s hs)
  change (x l.keep).toNat+(x l.u).toNat+(x l.v).toNat=1 at left
  change (x l.other).toNat+(x l.u).toNat+(x l.v).toNat=1 at right
  cases a:x l.keep <;> cases b:x l.other <;> simp_all <;> omega

private theorem residual_iff [DecidableEq V] (W : Wiring V) (l : Link V) (x : V→Bool) :
    (formula (residual W l)).eval x=true ↔ ∀t∈W,Other l t → t.Holds (x ∘ mergeName l) := by
  rw [WiringResidue.checks]
  constructor
  · intro pass t ht other
    exact pass _ (List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true other⟩,rfl⟩)
  · rintro pass _ mem
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp mem
    exact pass t (List.mem_filter.mp ht).1 (of_decide_eq_true (List.mem_filter.mp ht).2)

theorem restrict_model [DecidableEq V] (W : Wiring V) (l : Link V) (ok : Eligible W l)
    (x : V→Bool) (model : (formula W).eval x=true) : (formula (residual W l)).eval x=true := by
  have eq := agrees W l ok x model
  have same : x ∘ mergeName l=x := by funext i;by_cases h:i=l.other <;> simp [mergeName,h,eq]
  rw [residual_iff,same]
  exact fun t ht _=>(WiringResidue.checks ..).mp model t ht

theorem extend_model [DecidableEq V] (W : Wiring V) (l : Link V) (ok : Eligible W l)
    (x : V→Bool) (model : (formula (residual W l)).eval x=true) :
    (formula W).eval (extend l x)=true := by
  obtain ⟨⟨ko,ku,kv,ou,ov,uv⟩,_,_,clean⟩:=ok
  have row (i : V) (h : i=l.keep ∨ i=l.other) : (l.row i).Holds (extend l x) := by
    rcases h with rfl|rfl <;> cases b:x l.keep <;>
      simp [Link.row,Triple.Holds,extend,mergeName,ku,kv,ou,ov,ko,Ne.symm uv,b]
  apply (WiringResidue.checks ..).mpr
  intro t ht
  by_cases a : Same t (l.row l.keep)
  · exact (same_holds _ _ _ a).mpr (row _ (.inl rfl))
  by_cases b : Same t (l.row l.other)
  · exact (same_holds _ _ _ b).mpr (row _ (.inr rfl))
  have extonly := clean t ht ⟨a,b⟩
  have fixed (i : V) (hi : i∈t.sites) : extend l x i=(x ∘ mergeName l) i := by
    have u : i≠l.u := fun eq=>extonly.1 (eq ▸ hi)
    have v : i≠l.v := fun eq=>extonly.2 (eq ▸ hi)
    simp [extend,u,v]
  simpa only [Triple.Holds,fixed t.a (by simp [Triple.sites]),fixed t.b (by simp [Triple.sites]),
    fixed t.c (by simp [Triple.sites])] using ((residual_iff W l x).mp model t ht ⟨a,b⟩)

theorem sat_iff [DecidableEq V] (W : Wiring V) (l : Link V) (ok : Eligible W l) :
    (∃ x,(formula W).eval x=true) ↔ ∃x,(formula (residual W l)).eval x=true :=
  ⟨fun ⟨x,h⟩=>⟨x,restrict_model W l ok x h⟩,fun ⟨x,h⟩=>⟨extend l x,extend_model W l ok x h⟩⟩

/-- At most six orientations per junction, paired with the occurring names.
All candidates are generated from the visible rows. -/
def choices (W : Wiring V) : List (Link V) :=
  let names:=W.flatMap Triple.sites
  W.flatMap (fun t=>t.sites.permutations.flatMap (fun ls=>match ls with
    | [a,u,v]=>names.map (fun b=>⟨a,b,u,v⟩)
    | _=>[]))

theorem offered (W : Wiring V) (l : Link V) (ok : Eligible W l) : l∈choices W := by
  obtain ⟨_,⟨t,ht,h₁⟩,⟨s,hs,h₂⟩,_⟩:=ok
  have otherName : l.other∈s.sites := h₂.mem_iff.mpr (by simp [Link.row,Triple.sites])
  apply List.mem_flatMap.mpr
  refine ⟨t,ht,List.mem_flatMap.mpr ⟨[l.keep,l.u,l.v],List.mem_permutations.mpr h₁.symm,?_⟩⟩
  exact List.mem_map.mpr ⟨l.other,List.mem_flatMap.mpr ⟨s,hs,otherName⟩,rfl⟩

def Exact [DecidableEq V] (W : Wiring V) (l : Link V) : Prop :=
  Eligible W l ∧ WiringResidue.hits W l.u=2 ∧ WiringResidue.hits W l.v=2
instance [DecidableEq V] (W : Wiring V) (l : Link V) : Decidable (Exact W l) := by
  unfold Exact;infer_instance

def find [DecidableEq V] (W : Wiring V) := (choices W).find? (fun l=>decide (Exact W l))

theorem find_iff [DecidableEq V] (W : Wiring V) : (find W).isSome=true ↔ ∃l,Exact W l := by
  simp only [find,List.find?_isSome,decide_eq_true_eq]
  exact ⟨fun ⟨l,_,h⟩=>⟨l,h⟩,fun ⟨l,h⟩=>⟨l,offered W l h.1,h⟩⟩

theorem find_exact [DecidableEq V] (W : Wiring V) (l : Link V) (hit : find W=some l) :
    Exact W l := of_decide_eq_true (List.find?_some (p:=fun j=>decide (Exact W j)) hit)

theorem found_sat_iff [DecidableEq V] (W : Wiring V) (l : Link V) (hit : find W=some l) :
    (∃ x,(formula W).eval x=true) ↔ ∃x,(formula (residual W l)).eval x=true :=
  sat_iff W l (find_exact W l hit).1

end PhysicalPnp.WiringPrivatePair
