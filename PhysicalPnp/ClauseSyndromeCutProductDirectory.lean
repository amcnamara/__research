import PhysicalPnp.ClauseSyndromeCutProduct
import PhysicalPnp.ClauseSyndromeWork

/-! Certify disjoint switch scopes from their public records in the given
order, and query the unmodified first-round table of the repeated batch.
Every accepted query returns both first- and second-round histories. -/
namespace PhysicalPnp.ClauseSyndrome.Cut.Product

open scoped symmDiff
open private scope_card separate batch_support from PhysicalPnp.ClauseSyndromeCutOrder

def survey (seen : Signal r) : List (Cell r)→Counted (Option (Signal r))
  | []=>⟨some seen,0⟩
  | c::cs=>
    if Disjoint seen (scope c) then
      let tail:=survey (seen∪scope c) cs
      ⟨tail.value,tail.calls+1⟩
    else ⟨none,1⟩

private theorem across (s : Signal r) (cs : List (Cell r)) :
    (∀c∈cs,Disjoint s (scope c)) ↔ Disjoint s (support cs) := by
  induction cs with
  | nil=>simp [support]
  | cons c cs ih=>simp [support,Finset.disjoint_union_right,←ih]

theorem surveyed (seen : Signal r) (cs : List (Cell r)) (u : Signal r) :
    (survey seen cs).value=some u ↔ Separate cs ∧ Disjoint seen (support cs) ∧ seen∪support cs=u := by
  induction cs generalizing seen with
  | nil=>simp [survey,Separate,support]
  | cons c cs ih=>
    by_cases clear : Disjoint seen (scope c)
    · rw [survey,if_pos clear]
      change (survey (seen∪scope c) cs).value=some u ↔ _
      rw [ih]
      simp only [Separate,List.pairwise_cons,support,Finset.disjoint_union_right,
        Finset.disjoint_union_left,across,clear,true_and,Finset.union_assoc]
      tauto
    · simp [survey,clear,support,Finset.disjoint_union_right]

theorem survey_calls (seen : Signal r) (cs : List (Cell r)) : (survey seen cs).calls≤cs.length := by
  induction cs generalizing seen with
  | nil=>rfl
  | cons c cs ih=>
    have tail:=ih (seen∪scope c)
    by_cases clear : Disjoint seen (scope c) <;> simp [survey,clear]
    omega

def publicQuery (cs : List (Cell r)) (covered : Signal r) (bits : Fin r→Bool) :=
  if target bits⊆covered then (visit bits cs).tape else none

theorem public_query (cs : List (Cell r)) (covered : Signal r) (ok : (survey ∅ cs).value=some covered)
    (bits : Fin r→Bool) :
    (publicQuery cs covered bits).isSome=true ↔ target bits∈outputs cs := by
  have ⟨sep,_,eq⟩:=(surveyed ..).mp ok
  have eq':support cs=covered:=by simpa using eq
  subst covered
  by_cases sub : target bits⊆support cs
  · simpa [publicQuery,sub,Finset.inter_eq_right.mpr sub] using complete bits cs sep
  · have absent : target bits∉outputs cs := fun h=>sub (output_subset cs _ h)
    simp [publicQuery,sub,absent]

theorem keys (cs : List (Cell r)) (s : Signal r) :
    s∈(atCut cs cs ∅).rows.map Entry.key ↔ s∈outputs cs := by
  have ok:=atCut_correct cs cs (∅ : Signal r)
  constructor
  · intro present
    obtain ⟨e,mem,rfl⟩:=List.mem_map.mp present
    obtain ⟨v,read,_,eq⟩:=ok.witness e mem
    have inside:=(reachable ..).mpr ⟨_,read⟩
    simpa [eq,Finset.inter_eq_left.mpr (output_subset cs v inside)] using inside
  · intro inside
    have sub:=output_subset cs s inside
    have settled : Agrees s ∅ (support cs) := fun i hi=>by simp [show i∉s from fun h=>hi (sub h)]
    obtain ⟨e,found,eq⟩:=ok.represents s inside settled
    exact List.mem_map.mpr ⟨e,found,eq.trans (Finset.inter_eq_left.mpr sub)⟩

theorem batch_separate (m : ℕ) : Separate (Order.batch m) := by
  have nd:=List.nodup_finRange m
  change (List.finRange m).Pairwise (·≠·) at nd
  exact List.pairwise_map.mpr (nd.imp fun neq=>separate _ _ neq)

/-- The query has 4m addressed bits. It can read them in place; no tabulation
of the 3^m reachable keys and no permutation of the records is required. -/
def atMidpoint (m : ℕ) (bits : Vector Bool (m*4)) := visit bits.get (Order.batch m)

theorem midpoint (m : ℕ) (bits : Vector Bool (m*4)) :
    ((atMidpoint m bits).tape.isSome=true ↔ target bits.get∈(atCut (Order.batch m) (Order.batch m) ∅).rows.map Entry.key) ∧
    (atMidpoint m bits).tests≤m ∧ (atMidpoint m bits).probes≤4*m ∧
    (atCut (Order.batch m) (Order.batch m) ∅).rows.length=3^m := by
  rw [keys]
  have v:=complete bits.get _ (batch_separate m)
  have bounds:=price bits.get (Order.batch m) 4 (by
    rintro c mem
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp mem
    exact (scope_card i).le)
  exact ⟨by simpa [atMidpoint,batch_support] using v,by simpa [Order.batch] using bounds.1,
    by simpa [Order.batch] using bounds.2,Order.batch_states m⟩

theorem restore_both (m : ℕ) (bits : Vector Bool (m*4)) (ks : List Choice)
    (yes : (atMidpoint m bits).tape=some ks) :
    reading (Order.batch m) ks=some (target bits.get) ∧
    reading (Order.batch m++Order.batch m) (ks++ks)=some ∅ := by
  have first:=sound bits.get _ (batch_separate m) ks yes
  rw [batch_support,Finset.univ_inter] at first
  exact ⟨first,by simpa using reading_append _ _ _ _ _ _ first first⟩

end PhysicalPnp.ClauseSyndrome.Cut.Product
