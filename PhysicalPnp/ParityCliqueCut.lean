import PhysicalPnp.IsingPatchNetwork
import PhysicalPnp.ParityBasisPlan

/-! Any order of all pair measurements has a prefix where one more edge
first joins the graph. Its complement contains a spanning complete
bipartite graph. These properties are stated by their action on binary
vertex colorings. -/
namespace PhysicalPnp.ParityCliqueCut

abbrev Word := ParityBasis.Word
abbrev Edge := IsingPatchNetwork.Increasing
def outcome (x : Word m) (e : Edge m) : Bool := x e.val.1 ^^ x e.val.2
def observe (edges : List (Edge m)) (x : Word m) : Word edges.length :=
  fun i=>outcome x edges[i]

def Consistent (pre post : List (Edge m)) (a : Word pre.length) (b : Word post.length) : Prop :=
  ∃x,observe pre x=a ∧ observe post x=b

/-- The only vertex colorings constant across all listed edges are constant. -/
def Rigid (edges : List (Edge m)) : Prop :=
  ∀z : Word m,(∀e∈edges,z e.val.1=z e.val.2) → ∀i j,z i=z j

private theorem between {i j : Fin m} (different : i≠j) :
    ∃e : Edge m,e.val=(i,j) ∨ e.val=(j,i) := by
  rcases lt_or_gt_of_ne different with h|h
  · exact ⟨⟨_,h⟩,Or.inl rfl⟩
  · exact ⟨⟨_,h⟩,Or.inr rfl⟩

theorem complete_rigid (edges : List (Edge m)) (all : ∀e,e∈edges) : Rigid edges := by
  intro z agree i j
  by_cases h : i=j
  · rw [h]
  · obtain ⟨e,eq|eq⟩ := between h
    · simpa [eq] using agree e (all e)
    · simpa [eq] using (agree e (all e)).symm

private theorem empty_flexible (hm : 2≤m) : ¬Rigid ([] : List (Edge m)) := by
  let i : Fin m := ⟨0,by omega⟩
  let j : Fin m := ⟨1,by omega⟩
  have ne : j≠i := by intro h; have := congrArg Fin.val h; simp [i,j] at this
  intro rigid
  have h := rigid (fun v=>decide (v=i)) (by simp) i j
  simp [ne] at h

private theorem first (pre rest : List (Edge m)) (before : ¬Rigid pre) (after : Rigid (pre++rest)) :
    ∃p e r,pre++rest=p++e::r ∧ ¬Rigid p ∧ Rigid (p++[e]) := by
  induction rest generalizing pre with
  | nil => exact (before (by simpa using after)).elim
  | cons e rest ih =>
    by_cases h : Rigid (pre++[e])
    · exact ⟨pre,e,rest,rfl,before,h⟩
    · obtain ⟨p,f,r,eq,a,b⟩ := ih (pre++[e]) h (by simpa using after)
      exact ⟨p,f,r,by simpa using eq,a,b⟩

/-- A nonconstant coloring preserved by the prefix puts every crossing
edge into the suffix. Each pair of same-color vertices shares a neighbor
of the opposite color. -/
theorem complement_rigid (pre post : List (Edge m)) (all : ∀e,e∈pre++post) (flex : ¬Rigid pre) :
    Rigid post := by
  unfold Rigid at flex
  push_neg at flex
  obtain ⟨c,old,p,q,pq⟩ := flex
  intro z agree
  have cross (i j : Fin m) (ne : c i≠c j) : z i=z j := by
    obtain ⟨e,eq|eq⟩ := between (fun h=>ne (congrArg c h))
    · have absent : e∉pre := fun h=> ne (by simpa [eq] using old e h)
      have found : e∈post := (List.mem_append.mp (all e)).resolve_left absent
      simpa [eq] using agree e found
    · have absent : e∉pre := fun h=> ne (by simpa [eq] using (old e h).symm)
      have found : e∈post := (List.mem_append.mp (all e)).resolve_left absent
      simpa [eq] using (agree e found).symm
  intro i j
  by_cases same : c i=c j
  · by_cases ip : c i=c p
    · have iq : c i≠c q := fun eq=>pq (ip.symm.trans eq)
      exact (cross i q iq).trans (cross j q (same ▸ iq)).symm
    · exact (cross i p ip).trans (cross j p (same ▸ ip)).symm
  · exact cross i j same

theorem first_bridge (edges : List (Edge m)) (hm : 2≤m) (all : ∀e,e∈edges) :
    ∃ pre e rest,edges=pre++e::rest ∧ ¬Rigid pre ∧ Rigid (pre++[e]) ∧ Rigid (e::rest) := by
  obtain ⟨p,e,r,eq,flex,rid⟩ := first [] edges (empty_flexible hm) (by simpa using complete_rigid edges all)
  change edges=p++e::r at eq
  exact ⟨p,e,r,eq,flex,rid,complement_rigid _ _ (fun f=>eq ▸ all f) flex⟩

theorem observe_eq_iff (es : List (Edge m)) (x y : Word m) :
    observe es x=observe es y ↔ ∀e∈es,outcome x e=outcome y e := by
  constructor
  · intro eq e he
    obtain ⟨j,h⟩ := List.get_of_mem he
    exact h ▸ congrFun eq j
  · intro h; funext i; exact h _ (List.getElem_mem ..)

private theorem xor_square (a b c d : Bool) : ((a ^^ b)=(c ^^ d)) ↔ ((a ^^ c)=(b ^^ d)) := by
  revert a b c d; decide

theorem rigid_outcomes {es : List (Edge m)} (rigid : Rigid es) {x y : Word m}
    (agree : observe es x=observe es y) : ∀e,outcome x e=outcome y e := by
  have equal := (observe_eq_iff es x y).1 agree
  have flat := rigid (fun i=>x i ^^ y i) (fun e h=>(xor_square ..).1 (equal e h))
  exact fun e=>(xor_square ..).2 (flat e.val.1 e.val.2)

def free (e : Edge m) : Finset (Fin m) := (Finset.univ.erase e.val.1).erase e.val.2

theorem free_card (e : Edge m) : (free e).card=m-2 := by
  have distinct := ne_of_gt e.property
  simp [free,Finset.card_erase_of_mem,distinct]
  omega

def pinned (e : Edge m) (a : ↥(free e)→Bool) (i : Fin m) : Bool :=
  if h : i∈free e then a ⟨i,h⟩ else false

private theorem pinned_injective (e : Edge m) : Function.Injective (pinned e) := by
  intro a b eq; funext i
  simpa [pinned,i.property] using congrFun eq i.val

private theorem pinned_prefix {pre : List (Edge m)} {e : Edge m} (rigid : Rigid (pre++[e]))
    {a b : ↥(free e)→Bool} (h : observe pre (pinned e a)=observe pre (pinned e b)) : a=b := by
  let x := pinned e a
  let y := pinned e b
  have eq := (observe_eq_iff pre x y).1 h
  have zeros (f : ↥(free e)→Bool) : pinned e f e.val.1=false ∧ pinned e f e.val.2=false := by
    simp [pinned,free]
  have flat := rigid (fun i=>x i ^^ y i) (by
    intro f hf
    rcases List.mem_append.mp hf with h|h
    · exact (xor_square ..).1 (eq f h)
    · have fe : f=e := by simpa using h
      subst f
      simp [x,y,(zeros a).1,(zeros a).2,(zeros b).1,(zeros b).2])
  apply pinned_injective e
  funext i
  have same := flat i e.val.1
  change (x i ^^ y i)=_ at same
  simp [x,y,(zeros a).1,(zeros b).1] at same
  exact same

theorem distinguish {pre post : List (Edge m)} {e : Edge m}
    (prefixRigid : Rigid (pre++[e])) (suffixRigid : Rigid post) (a b : ↥(free e)→Bool) :
    Consistent pre post (observe pre (pinned e a)) (observe post (pinned e b)) ↔ a=b := by
  constructor
  · rintro ⟨x,left,right⟩
    apply pinned_prefix prefixRigid
    rw [←left]
    apply (observe_eq_iff pre _ _).2
    exact fun edge _=>rigid_outcomes suffixRigid right edge
  · rintro rfl; exact ⟨_,rfl,rfl⟩

/-- A public order may repeat edges. The cut index is common to all exact
one-way readers, all choices of message alphabet and all assignments. -/
theorem all_orders (edges : List (Edge m)) (hm : 2≤m) (all : ∀e,e∈edges) :
    ∃q<edges.length, ∀ {M : Type} [Fintype M]
      (send : Word (edges.take q).length→M) (read : M→Word (edges.drop q).length→Bool),
      (∀a b,read (send a) b=true ↔ Consistent (edges.take q) (edges.drop q) a b) →
      2^(m-2)≤Fintype.card M := by
  obtain ⟨pre,e,rest,rfl,_,prefixRigid,suffixRigid⟩ := first_bridge edges hm all
  refine ⟨pre.length,by simp,?_⟩
  rw [List.take_left,List.drop_left]
  intro M _ send read ok
  have inj : Function.Injective (fun a : ↥(free e)→Bool=>send (observe pre (pinned e a))) := by
    intro a b h
    apply (distinguish prefixRigid suffixRigid a b).1
    apply (ok _ _).1
    change send (observe pre (pinned e a))=send (observe pre (pinned e b)) at h
    rw [h]
    exact (ok _ _).2 ⟨_,rfl,rfl⟩
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,free_card] using Fintype.card_le_of_injective _ inj

theorem all_orders_bits (edges : List (Edge m)) (hm : 2≤m) (all : ∀e,e∈edges) :
    ∃q<edges.length, ∀ b (send : Word (edges.take q).length→Word b)
      (read : Word b→Word (edges.drop q).length→Bool),
      (∀a c,read (send a) c=true ↔ Consistent (edges.take q) (edges.drop q) a c) → m-2≤b := by
  obtain ⟨q,bound,lower⟩ := all_orders edges hm all
  refine ⟨q,bound,?_⟩
  intro b send read ok
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).1
  simpa only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using lower send read ok

/-- Pair parities can always be represented in a frame with any designated
vertex set to false. -/
def normalize (v : Fin m) (x : Word m) : Word m := fun i=>x i ^^ x v

@[simp] theorem normalize_at (v : Fin m) (x : Word m) : normalize v x v=false := by simp [normalize]

private theorem xor_common (a b c : Bool) : ((a ^^ c) ^^ (b ^^ c))=(a ^^ b) := by
  revert a b c; decide

@[simp] theorem observe_normalize (v : Fin m) (edges : List (Edge m)) (x : Word m) :
    observe edges (normalize v x)=observe edges x :=
  (observe_eq_iff _ _ _).2 (fun _ _=>xor_common ..)

theorem consistent_at (v : Fin m) (pre post : List (Edge m)) (a : Word pre.length) (b : Word post.length) :
    Consistent pre post a b ↔ ∃x,x v=false ∧ observe pre x=a ∧ observe post x=b := by
  constructor
  · rintro ⟨x,p,s⟩; exact ⟨normalize v x,normalize_at v x,by simpa using p,by simpa using s⟩
  · rintro ⟨x,_,p,s⟩; exact ⟨x,p,s⟩

end PhysicalPnp.ParityCliqueCut
