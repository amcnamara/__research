import PhysicalPnp.ClauseSyndromeDeficient
import PhysicalPnp.ClauseSyndromeWork

/-! Materialize each cell's component representative once. For a component
away from the zero vertex, counting these entries gives its exact capacity.
The reader needs no subset enumeration to obtain its forbidden components. -/
namespace PhysicalPnp.ClauseSyndrome.Deficient

open ClauseEqualityQuotient (Labels read compile rep)
open Transversal (neighborhood)
open Transversal.Graph (pairs component node)
open private neighbor_class from PhysicalPnp.ClauseSyndromeTransversalClasses

def directory (cs : List (Cell k)) : Vector (Cell k) cs.length := ⟨cs.toArray,by simp⟩
@[simp] theorem directory_get (cs : List (Cell k)) (i : Fin cs.length) : (directory cs).get i=cs.get i := by
  simp [directory,Vector.get]

def owners (cs : List (Cell k)) (tags : Labels (k+1)) : Vector (Fin (k+1)) cs.length :=
  let table := directory cs
  Vector.ofFn fun i=>read tags (node (table.get i).left)

theorem capacity (cs : List (Cell k)) (axes : Axis.Aligned cs) (a : Fin (k+1)) (away : rep (pairs cs) 0≠a) :
    neighborhood cs (component cs a) =
      Finset.univ.filter (fun i=> (owners cs (compile (pairs cs))).get i=a) := by
  ext j
  have ownerAt (i : Fin cs.length) : (owners cs (compile (pairs cs))).get i=
      rep (pairs cs) (node (cs.get i).left) := by simp [owners,Vector.get,ClauseEqualityQuotient.rep,directory]
  simp only [ownerAt,Finset.mem_filter,Finset.mem_univ,true_and]
  change j∈neighborhood cs (component cs a) ↔ rep (pairs cs) (node (cs.get j).left)=a
  constructor
  · intro mem
    obtain ⟨i,inside,edge⟩ := Finset.mem_biUnion.mp mem
    have same := neighbor_class cs axes (i:=i) (j:=j) (by simpa [Axis.neighbors] using edge)
    exact same.symm.trans ((Transversal.Graph.mem_component ..).mp inside)
  · intro own
    by_cases seen : (cs.get j).left.Nonempty
    · let i := (cs.get j).left.min' seen
      have eq : node (cs.get j).left=i.succ := by rw [node,dif_pos seen]
      have inside : i∈component cs a := (Transversal.Graph.mem_component ..).mpr (eq ▸ own)
      exact Finset.mem_biUnion.mpr ⟨i,inside,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Or.inl (Finset.min'_mem _ seen)⟩⟩
    · rw [node,dif_neg seen] at own
      exact (away own).elim

def scan (tags : Labels (k+1)) (table : Vector (Fin (k+1)) m) :
    List (Fin (k+1))→Counted (List (Signal k))
  | []=>⟨[],0⟩
  | a::rest=>
    let next := scan tags table rest
    if read tags 0=a then ⟨next.value,next.calls+1⟩ else
      let vs := (Finset.univ : Signal k).filter (fun i=>read tags i.succ=a)
      let ns := (Finset.univ : Signal m).filter (fun i=>table.get i=a)
      ⟨if ns.card<vs.card then vs::next.value else next.value,next.calls+1+k+m⟩

def report (cs : List (Cell k)) :=
  let tags := compile (pairs cs)
  scan tags (owners cs tags) (List.finRange (k+1))

theorem value (cs : List (Cell k)) (axes : Axis.Aligned cs) : (report cs).value=blocks cs := by
  let tags := compile (pairs cs)
  let row (a : Fin (k+1)) : Option (Signal k) :=
    let vs := component cs a
    if rep (pairs cs) 0≠a ∧ (neighborhood cs vs).card<vs.card then some vs else none
  change (scan tags (owners cs tags) (List.finRange (k+1))).value=(List.finRange (k+1)).filterMap row
  generalize List.finRange (k+1)=roots
  induction roots with
  | nil=>rfl
  | cons a as ih=>
    by_cases ground : rep (pairs cs) 0=a
    · have eq : read tags 0=a := ground
      simp [scan,row,ground,eq,ih]
    · have ne : read tags 0≠a := ground
      have nr := capacity cs axes a ground
      simp only [scan,if_neg ne,ih,List.filterMap_cons]
      change (if (Finset.univ.filter (fun i=>(owners cs (compile (pairs cs))).get i=a)).card<
          (component cs a).card then component cs a :: as.filterMap row else as.filterMap row)=_
      rw [←nr]
      by_cases shortage : (neighborhood cs (component cs a)).card<(component cs a).card <;>
        simp [row,ground,shortage]

/-- One ground check per candidate root. An ungrounded root scans k label
representatives and m cell owners. The preceding union-of-classes compiler
has its separate public operation count in Graph.join_work. -/
theorem inspections (cs : List (Cell k)) : (report cs).calls≤(k+1)*(1+k+cs.length) := by
  have visit {m : ℕ} (tags : Labels (k+1)) (table : Vector (Fin (k+1)) m) (roots : List (Fin (k+1))) :
      (scan tags table roots).calls≤roots.length*(1+k+m) := by
    induction roots with
    | nil=>simp [scan]
    | cons a as ih=>
      by_cases ground : read tags 0=a <;>
        simp only [scan,ground,if_true,if_false,List.length_cons,Nat.add_mul,Nat.one_mul] <;> omega
  simpa [report] using visit (compile (pairs cs)) (owners cs (compile (pairs cs))) (List.finRange (k+1))

end PhysicalPnp.ClauseSyndrome.Deficient
