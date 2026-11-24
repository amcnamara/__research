import PhysicalPnp.ClauseTwoTerminalConflictSupport
import PhysicalPnp.SignedCutFlowSolver

/-! Undirected search on the actual switch directory. Each forward/reverse
record retains its physical rail identifier. The reachable cut certifies
failure whenever selected records would have to separate the terminals. -/
namespace PhysicalPnp.ClauseTwoTerminal.Conflict

open ClauseSyndrome (Signal)
open scoped symmDiff
open SignedCutFlow (Digraph)

structure Link (P : Public) where
  port : Rail P
  src : Fin P.width
  dst : Fin P.width

def link (P : Public) (e : Rail P) (back : Bool) : Link P :=
  let a := arc P e
  if back then ⟨e,a.dst,a.src⟩ else ⟨e,a.src,a.dst⟩

def ports (P : Public) : List (Rail P) :=
  (List.finRange P.switches.length).flatMap fun j=>[(j,false),(j,true)]

@[simp] theorem in_ports (P : Public) (e : Rail P) : e∈ports P := by
  rcases e with ⟨j,b⟩; cases b <;> simp [ports]

def records (P : Public) (a : Mask P) :=
  (ports P).flatMap fun e=>if e∈a then [link P e false,link P e true] else []

theorem record_iff (P : Public) (a : Mask P) (l : Link P) : l∈records P a ↔
    ∃e∈a,∃b : Bool,l=link P e b := by
  simp only [records,List.mem_flatMap,in_ports,true_and]
  apply exists_congr; intro e
  by_cases act:e∈a <;> simp [act,Bool.exists_bool]

private theorem record_le (P : Public) (a : Mask P) : (records P a).length≤4*P.switches.length := by
  have h (ps : List (Rail P)) : (ps.flatMap (fun e=>if e∈a then [link P e false,link P e true] else [])).length≤2*ps.length := by
    induction ps with
    | nil => simp
    | cons p ps ih => simp only [List.flatMap_cons,List.length_append,List.length_cons]; split <;> simp_all <;> omega
  have len : (ports P).length=2*P.switches.length := by simp [ports,List.length_flatMap]; omega
  exact (h _).trans (by rw [len]; omega)

def graph (P : Public) (ls : List (Link P)) : Digraph P.width ls.length :=
  SignedCutFlow.ofRecords ((ls.map (fun e=>(e.src,e.dst))).toArray.toVector.cast (by simp))

@[simp] theorem graph_tail (P : Public) (ls : List (Link P)) (e : Fin ls.length) :
    (graph P ls).tail e=(ls.get e).src := by simp [graph,SignedCutFlow.ofRecords,SignedCutFlow.read,List.get_eq_getElem]

@[simp] theorem graph_head (P : Public) (ls : List (Link P)) (e : Fin ls.length) :
    (graph P ls).head e=(ls.get e).dst := by simp [graph,SignedCutFlow.ofRecords,SignedCutFlow.read,List.get_eq_getElem]

def pathMask (P : Public) (ls : List (Link P)) : List (Fin ls.length)→Mask P
  | []=>∅
  | i::is=>{(ls.get i).port} ∆ pathMask P ls is

private theorem incidence (P : Public) (e : Rail P) (back : Bool) :
    signal P (link P e back).port=edge (link P e back).src (link P e back).dst := by
  cases back <;> simp [link,signal,edge,symmDiff_comm]

private theorem insert_xor {α : Type} [DecidableEq α] (e : α) (a : Finset α) (h : e∉a) :
    insert e a={e} ∆ a := by
  ext z; by_cases same:z=e <;> simp_all [Finset.mem_symmDiff]

theorem monochrome (P : Public) (u : Mask P) (color : Fin P.width→Bool)
    (quiet : ∀e∈u,color (arc P e).src=color (arc P e).dst) :
    ClauseWalsh.parity (flux P u) color=false := by
  induction u using Finset.induction_on with
  | empty => simp
  | @insert e u fresh ih =>
    have same := quiet e (Finset.mem_insert_self ..)
    have later := ih (fun z hz=>quiet z (Finset.mem_insert_of_mem hz))
    rw [insert_xor _ _ fresh,flux_add,flux_one,ClauseWalsh.parity_symmDiff,later]
    simp [signal,edge,ClauseWalsh.parity_symmDiff,same]

private theorem path_facts (P : Public) (a : Mask P) (v : Fin P.width)
    (p : List (Fin (records P a).length)) (ok : SignedCutFlow.ResidualPath
      (graph P (records P a)) (SignedCutFlow.empty _) P.source v p) :
    pathMask P (records P a) p⊆a ∧ flux P (pathMask P (records P a) p)=edge P.source v := by
  induction ok with
  | start => simp [pathMask,edge]
  | step e old fresh ih =>
    obtain ⟨z,live,b,at_e⟩ := (record_iff P a _).mp (List.get_mem (records P a) e)
    have prior := ih.2
    simp only [SignedCutFlow.residualTail,SignedCutFlow.empty,SignedCutFlow.read,Vector.getElem_replicate,
      Bool.false_eq_true,if_false,graph_tail] at prior
    simp only [SignedCutFlow.residualHead,SignedCutFlow.empty,SignedCutFlow.read,Vector.getElem_replicate,
      Bool.false_eq_true,if_false,graph_head]
    constructor
    · intro j mem
      rcases Finset.mem_symmDiff.mp mem with left|right
      · have same := Finset.mem_singleton.mp left.1
        rw [same,at_e]; cases b <;> exact live
      · exact ih.1 right.1
    · rw [pathMask,flux_add,flux_one,prior,at_e,incidence,symmDiff_comm,splice]

structure Job (α : Type) where
  value : α
  probes : ℕ
  work : ℕ

/-- A raw predecessor path plus its reached-set certificate is built by
the existing unit-record search. No Gaussian solver is used here. -/
def route (P : Public) (a : Mask P) : Job (Option (Mask P)) :=
  let ls := records P a
  let out := SignedCutFlow.search (graph P ls) (SignedCutFlow.empty _) P.source
  let raw := SignedCutFlow.read out.table P.sink
  ⟨raw.map (pathMask P ls),out.probes,
    80*(P.switches.length+1)^3+8*(P.width+1)^2+16*(out.probes+1)+8*(P.width+1)*(out.inserts+1)⟩

theorem route_sound (P : Public) (a u : Mask P) (ok : (route P a).value=some u) :
    u⊆a ∧ flux P u=P.target := by
  obtain ⟨p,found,rfl⟩:=Option.map_eq_some_iff.mp ok
  have spec := SignedCutFlow.search_spec (graph P (records P a)) (SignedCutFlow.empty _) P.source
  exact path_facts P a P.sink p (spec.1.record _ _ found).1

theorem route_complete (P : Public) (a : Mask P) :
    (route P a).value.isSome=true ↔ ∃u⊆a,flux P u=P.target := by
  let ls:=records P a
  let G := graph P ls
  let out := SignedCutFlow.search G (SignedCutFlow.empty _) P.source
  let color := SignedCutFlow.seen out.table
  obtain ⟨sound,closed,_,_⟩:=SignedCutFlow.search_spec G (SignedCutFlow.empty _) P.source
  constructor
  · intro h; obtain ⟨u,ok⟩:=Option.isSome_iff_exists.mp h
    exact ⟨u,route_sound P a u ok⟩
  · rintro ⟨u,sub,eq⟩
    have both (e : Rail P) (yes : e∈a) (b : Bool) :
        color (link P e b).src=true → color (link P e b).dst=true := by
      have mem : link P e b∈ls := (record_iff ..).mpr ⟨e,yes,b,rfl⟩
      obtain ⟨idx,hl⟩ := List.mem_iff_get.mp mem
      simpa [G,SignedCutFlow.residualTail,SignedCutFlow.residualHead,SignedCutFlow.empty,
        SignedCutFlow.read,←hl,color] using closed idx
    have quiet (e : Rail P) (hit : e∈u) : color (arc P e).src=color (arc P e).dst :=
      Bool.eq_iff_iff.mpr ⟨both e (sub hit) false,both e (sub hit) true⟩
    have zero:=monochrome P u color quiet
    rw [eq] at zero
    have start : color P.source=true := sound.root
    have end_ : color P.sink=true := by
      simpa [Public.target,edge,ClauseWalsh.parity_symmDiff,start] using zero
    obtain ⟨p,hit⟩:=Option.isSome_iff_exists.mp end_
    exact Option.isSome_iff_exists.mpr ⟨_,Option.map_eq_some_iff.mpr ⟨p,hit,rfl⟩⟩

theorem route_work (P : Public) (a : Mask P) :
    (route P a).probes≤P.width*(4*P.switches.length) ∧
    (route P a).work≤160*(P.width+1)^2*(P.switches.length+1)^3 := by
  let o := SignedCutFlow.search (graph P (records P a)) (SignedCutFlow.empty _) P.source
  have spec := SignedCutFlow.search_spec (graph P (records P a)) (SignedCutFlow.empty _) P.source
  have probes : o.probes≤P.width*(4*P.switches.length) :=
    spec.2.2.1.trans (Nat.mul_le_mul_left _ (record_le P a))
  have ins : o.inserts≤P.width := spec.2.2.2
  refine ⟨probes,?_⟩
  change _ + _ + 16*(o.probes+1)+8*(P.width+1)*(o.inserts+1)≤_
  calc
    _ ≤ 80*(P.switches.length+1)^3+8*(P.width+1)^2+16*(P.width*(4*P.switches.length)+1)+
        8*(P.width+1)*(P.width+1) := by gcongr
    _ ≤ _ := by nlinarith only [Nat.zero_le (P.width^2*P.switches.length^3),
        Nat.zero_le (P.width*P.switches.length^3),Nat.zero_le (P.width*P.switches.length),
        Nat.zero_le (P.width^2*P.switches.length),Nat.zero_le (P.width^2*P.switches.length^2),
        Nat.zero_le (P.width*P.switches.length^2),Nat.zero_le ((P.switches.length+1)^3)]

end PhysicalPnp.ClauseTwoTerminal.Conflict
