import PhysicalPnp.ClauseMatchedPairs
import PhysicalPnp.ClauseSyndrome

/-! Transpose sparse parity equations into single-site syndrome columns.
A cell may select its first site, its optional second site, or neither.
The public owner map makes different cells' selected sites independent. -/
namespace PhysicalPnp.ClauseMatchedPairs.Syndrome

open ClauseSyndrome (Signal Cell Choice outputs)
open scoped symmDiff

def measure (es : List (Equation V)) (x : V→Bool) : Signal es.length :=
  Finset.univ.filter fun i=>parity x (es.get i).1

def target (es : List (Equation V)) : Signal es.length := Finset.univ.filter fun i=>(es.get i).2

theorem measured (es : List (Equation V)) (x : V→Bool) :
    measure es x=target es ↔ ∀e∈es,obey e x := by
  constructor
  · intro h e mem
    obtain ⟨i,rfl⟩:=List.mem_iff_get.mp mem
    apply Bool.eq_iff_iff.mpr
    simpa only [measure,target,Finset.mem_filter,Finset.mem_univ,true_and] using (Finset.ext_iff.mp h i)
  · intro h; ext i
    simp only [measure,target,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [show parity x (es.get i).1=(es.get i).2 from h _ (List.get_mem ..)]

private theorem parity_add (x y : V→Bool) (vs : List V) :
    parity (fun i=>x i ^^ y i) vs=(parity x vs ^^ parity y vs) := by
  induction vs with
  | nil=>rfl
  | cons i is ih=>
    change ((x i ^^ y i) ^^ parity _ is)=((x i ^^ parity x is) ^^ (y i ^^ parity y is))
    rw [ih]; cases x i <;> cases y i <;> cases parity x is <;> cases parity y is <;> rfl

theorem measure_add (es : List (Equation V)) (x y : V→Bool) :
    measure es (fun i=>x i ^^ y i) = measure es x ∆ measure es y := by
  ext i
  simp only [measure,Finset.mem_symmDiff,Finset.mem_filter,Finset.mem_univ,true_and,parity_add]
  cases parity x (es.get i).1 <;> cases parity y (es.get i).1 <;> decide

private theorem measure_zero (es : List (Equation V)) : measure es (fun _=>false)=∅ := by
  have zero (vs : List V) : parity (fun _=>false) vs=false := by induction vs <;> simp_all [parity]
  ext i; simp [measure,zero]

/-- On a one-hot input each row reads the parity of the number of occurrences
of that site. A repeated occurrence in a row cancels in pairs. -/
def column [DecidableEq V] (es : List (Equation V)) (v : V) : Signal es.length :=
  measure es (fun w=>decide (w=v))

structure Address (V : Type*) where
  first : V
  second : Option V

def Address.pick (a : Address V) : Choice→Option V
  | .off=>none | .left=>some a.first | .right=>a.second

def cell [DecidableEq V] (es : List (Equation V)) (a : Address V) : Cell es.length :=
  ⟨column es a.first,(a.second.map (column es)).getD ∅⟩

private theorem cell_read [DecidableEq V] (es : List (Equation V)) (a : Address V) (k : Choice) :
    (cell es a).read k = measure es (fun v=>decide (a.pick k=some v)) := by
  cases k with
  | off=>simp [cell,Cell.read,Address.pick,measure_zero]
  | left=>simp [cell,Cell.read,Address.pick,column,eq_comm]
  | right=>
    cases h:a.second with
    | none=>simp [cell,Cell.read,Address.pick,h,measure_zero]
    | some v=>simp [cell,Cell.read,Address.pick,h,column,eq_comm]

def combined (f : G→Signal r) : List G→Signal r
  | []=>∅ | g::gs=>f g ∆ combined f gs

private theorem same_sum (f h : G→Signal r) (gs : List G) (same : ∀g∈gs,f g=h g) :
    combined f gs=combined h gs := by
  induction gs with
  | nil=>rfl
  | cons v vs ih=>rw [combined,combined,same v List.mem_cons_self,ih (fun i hi=>same i (List.mem_cons_of_mem _ hi))]

/-- A nonrepeated order of cell names lets the decoder use an indexed
choice function, while preserving the order of the actual input list. -/
theorem choices [DecidableEq G] (gs : List G) (nd : gs.Nodup) (c : G→Cell r) (s : Signal r) :
    s∈outputs (gs.map c) ↔ ∃q : G→Choice,combined (fun g=>(c g).read (q g)) gs=s := by
  induction gs generalizing s with
  | nil=>simp [outputs,combined,eq_comm]
  | cons g gs ih=>
    rw [List.map_cons,ClauseSyndrome.mem_cons]
    have fresh:=(List.nodup_cons.mp nd).1
    have tail:=(List.nodup_cons.mp nd).2
    constructor
    · rintro ⟨k,ok⟩
      obtain ⟨q,hq⟩:=(ih tail _).mp ok
      let p:=Function.update q g k
      refine ⟨p,?_⟩
      have same : combined (fun i=>(c i).read (p i)) gs=combined (fun i=>(c i).read (q i)) gs :=
        same_sum _ _ _ fun i hi=>by have ne : i≠g := fun eq=>fresh (eq ▸ hi); simp [p,ne]
      simp [combined,same,hq,p]
    · rintro ⟨q,rfl⟩
      refine ⟨q g,(ih tail _).mpr ⟨q,?_⟩⟩
      simp [combined]

variable [DecidableEq V] [DecidableEq G]

def state (owner : V→G) (ports : G→Address V) (q : G→Choice) (v : V) :=
  decide ((ports (owner v)).pick (q (owner v))=some v)

private def partialState (owner : V→G) (ports : G→Address V) (q : G→Choice) (gs : List G) (v : V) :=
  if owner v∈gs then state owner ports q v else false

private theorem accumulate (es : List (Equation V)) (owner : V→G) (ports : G→Address V)
    (located : ∀g k v,(ports g).pick k=some v → owner v=g) (q : G→Choice) (gs : List G) (nd : gs.Nodup) :
    combined (fun g=>(cell es (ports g)).read (q g)) gs = measure es (partialState owner ports q gs) := by
  induction gs with
  | nil=>
    have empty : partialState owner ports q []=fun _=>false := by funext v; simp [partialState]
    simp only [combined,empty,measure_zero]
  | cons g gs ih=>
    rw [combined,cell_read,ih (List.nodup_cons.mp nd).2,←measure_add]
    congr 1; funext v
    by_cases atG : owner v=g
    · simp [partialState,List.mem_cons,state,atG,(List.nodup_cons.mp nd).1]
    · have other : (ports g).pick (q g)≠some v := fun h=>atG (located _ _ _ h)
      simp [partialState,List.mem_cons,atG,other]

/-- Sparse disjoint-site decoder. All sites have a listed owner and every
nonzero cell option selects a site owned by that cell. -/
theorem decoded (es : List (Equation V)) (owner : V→G) (ports : G→Address V)
    (located : ∀g k v,(ports g).pick k=some v → owner v=g) (gs : List G) (nd : gs.Nodup)
    (complete : ∀v,owner v∈gs) (s : Signal es.length) :
    s∈outputs (gs.map (fun g=>cell es (ports g))) ↔ ∃q,measure es (state owner ports q)=s := by
  rw [choices _ nd]
  apply exists_congr; intro q
  rw [accumulate es owner ports located q gs nd]
  have allSites : partialState owner ports q gs=state owner ports q := by
    funext v; simp [partialState,complete]
  rw [allSites]

end PhysicalPnp.ClauseMatchedPairs.Syndrome
