import PhysicalPnp.ClauseSyndromeTransversalClasses

/-! Write one forbidden coefficient set for every ungrounded label component
that has fewer supplying switches than labels. A physical solution is exactly
a binary solution of the target equation avoiding all these full sets. -/
namespace PhysicalPnp.ClauseSyndrome.Deficient

open ClauseEqualityQuotient (read compile rep)
open Transversal (neighborhood)
open Transversal.Graph (pairs component)
open Independent (mix axisCells basis)

/-- The public labels of all components are compiled once. Every potential
root is visited once; an empty class can never have a strict shortage. -/
def blocks (cs : List (Cell k)) : List (Signal k) :=
  let tags := compile (pairs cs)
  (List.finRange (k+1)).filterMap fun a =>
    let vertices := (Finset.univ : Signal k).filter (fun i=>read tags i.succ=a)
    if read tags 0≠a ∧ (neighborhood cs vertices).card<vertices.card then some vertices else none

theorem listed (cs : List (Cell k)) (b : Signal k) :
    b∈blocks cs ↔ ∃a : Fin (k+1), rep (pairs cs) 0≠a ∧
      (neighborhood cs (component cs a)).card<(component cs a).card ∧ component cs a=b := by
  unfold blocks
  simp only [List.mem_filterMap,List.mem_finRange,true_and]
  change (∃a, (if rep (pairs cs) 0≠a ∧ (neighborhood cs (component cs a)).card<(component cs a).card
    then some (component cs a) else none)=some b) ↔ _
  constructor
  · rintro ⟨a,entry⟩
    split at entry
    · exact ⟨a,‹_ ∧ _›.1,‹_ ∧ _›.2,Option.some.inj entry⟩
    · cases entry
  · rintro ⟨a,unrooted,small,rfl⟩
    exact ⟨a,if_pos ⟨unrooted,small⟩⟩

theorem physically_assignable (cs : List (Cell k)) (axes : Axis.Aligned cs) (u : Signal k) :
    Axis.Represents cs u ↔ ∀b∈blocks cs, ¬b⊆u := by
  rw [Transversal.Graph.individual_components cs axes]
  constructor
  · intro holds b mem sub
    obtain ⟨a,ungrounded,small,rfl⟩ := (listed ..).mp mem
    exact (Nat.not_lt_of_ge (holds a ungrounded sub)) small
  · intro avoid a ungrounded sub
    by_contra! short
    exact avoid _ ((listed ..).mpr ⟨a,ungrounded,short,rfl⟩) sub

theorem no_empty (cs : List (Cell k)) (b : Signal k) (m : b∈blocks cs) : b.Nonempty := by
  obtain ⟨a,_,small,rfl⟩ := (listed ..).mp m
  exact Finset.card_pos.mp (Nat.zero_lt_of_lt small)

theorem separate (cs : List (Cell k)) (a b : Signal k) (ha : a∈blocks cs) (hb : b∈blocks cs)
    (diff : a≠b) : Disjoint a b := by
  obtain ⟨i,_,_,rfl⟩ := (listed ..).mp ha
  obtain ⟨j,_,_,rfl⟩ := (listed ..).mp hb
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact diff (congrArg (component cs) (((Transversal.Graph.mem_component ..).mp hx).symm.trans
    ((Transversal.Graph.mem_component ..).mp hy)))

theorem count_bound (cs : List (Cell k)) : (blocks cs).length≤k+1 := by
  simpa [blocks] using List.length_filterMap_le (l:=List.finRange (k+1))
    (f:=fun a=>let s:=component cs a
                if rep (pairs cs) 0≠a ∧ (neighborhood cs s).card<s.card then some s else none)

def forbidden (cs : List (Cell r)) := blocks (axisCells cs)

theorem board (cs : List (Cell r)) (t : Signal r) :
    t∈outputs cs ↔ ∃u : Signal (basis cs).length,
      mix (basis cs) u=t ∧ ∀b∈forbidden cs, ¬b⊆u := by
  simp only [Independent.fiber_matching,physically_assignable _ (Independent.aligned cs),forbidden]

end PhysicalPnp.ClauseSyndrome.Deficient
