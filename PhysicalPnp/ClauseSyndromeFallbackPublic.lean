import PhysicalPnp.ClauseSyndromeFallbackCycle
import PhysicalPnp.ClauseSyndromeGroupingCycle

/-! The comparison uses the groups that public discovery actually returns.
A complementary dense-vector reader visits one target bit per named cell.
The bounds count target probes after preparing the reader, separately from
the size of a promoted group's materialized menu. -/
namespace PhysicalPnp.ClauseSyndrome.Fallback

open scoped symmDiff
open Cycle (cell board)
open Grouping (ring discover)
open private partial_read from PhysicalPnp.ClauseSyndromeCycle

def grouped (n k : ℕ) := (discover (ring n) k).groups (ring n)

def measured (n k : ℕ) := (compile (grouped n k)).run Finset.univ

theorem groups_small (n k : ℕ) (short : k<n+1) : grouped n k=singles (List.finRange (n+1)) := by
  obtain ⟨rest,past,_⟩:=Grouping.ring_stalls n k short
  simp only [grouped,Grouping.Plan.groups,Grouping.Plan.labels,Grouping.materialize,rest,past]
  simp [singles,List.map_map,Function.comp_def,ring,Vector.get]

theorem groups_large (n k : ℕ) (wide : n+1≤k) : grouped n k=[board n] := by
  obtain ⟨rest,past⟩:=Grouping.ring_saturates n k wide
  simp only [grouped,Grouping.Plan.groups,Grouping.Plan.labels,Grouping.materialize,rest,past]
  simp [board,ring,Vector.get]

/-- For all sub-ring group caps, the run on all-on target bits returns all
left choices after exactly this many Gaussian membership tests. -/
theorem discovered_count (n k : ℕ) (short : k<n+1) :
    (measured n k).value=(build (grouped n k)).run Finset.univ ∧
    (measured n k).value=some (List.replicate (n+1) Choice.left) ∧
    (measured n k).calls=(3^(n+1)+1)/2 := by
  refine ⟨faithful ..,?_⟩
  have all_ : (List.finRange (n+1)).toFinset=Finset.univ := by ext i; simp
  have len := exact_calls (List.finRange (n+1)) (List.nodup_finRange _) (by
    intro eq; have h:=congrArg List.length eq; simp at h)
  simp only [all_,List.map_const',List.length_finRange] at len
  unfold measured
  rw [groups_small n k short]
  exact ⟨len.1,by omega⟩

/-- Including the whole ring trades the fallback for one menu with
three entries per cell choice, over all joint settings. -/
theorem cap_dichotomy (n k : ℕ) :
    (k<n+1 ∧ (measured n k).calls=(3^(n+1)+1)/2) ∨
    (n+1≤k ∧ ∃g∈grouped n k,(menu g).length=3^(n+1)) := by
  by_cases short : k<n+1
  · exact Or.inl ⟨short,(discovered_count n k short).2.2⟩
  · have wide := Nat.le_of_not_gt short
    exact Or.inr ⟨wide,board n,by simp [groups_large n k wide],by simp [board]⟩

/-- One actual indexed bit read and one returned choice per cell. -/
def direct (x : Vector Bool (n+1)) : List (Fin (n+1))→Counted (List Choice)
  | []=>⟨[],0⟩
  | i::is=>
    let b:=x.get i
    let rest:=direct x is
    ⟨(if b then Choice.left else .off)::rest.value,1+rest.calls⟩

theorem direct_spec (x : Vector Bool (n+1)) (is : List (Fin (n+1))) :
    (direct x is).value=is.map (fun i=>if x.get i then Choice.left else .off) ∧ (direct x is).calls=is.length := by
  induction is with
  | nil=>exact ⟨rfl,rfl⟩
  | cons a is ih=>simp [direct,ih.1,ih.2,Nat.add_comm]

theorem direct_order (x : Vector Bool (n+1)) (is : List (Fin (n+1)))
    (order : is.Perm (List.finRange (n+1))) :
    reading (is.map cell) (direct x is).value=some (Finset.univ.filter fun i=>x.get i) ∧
    (direct x is).calls=n+1 := by
  let s:=Finset.univ.filter (fun i=>x.get i)
  have full : is.toFinset=Finset.univ := Finset.eq_univ_of_forall fun i=>
    List.mem_toFinset.mpr (order.mem_iff.mpr (List.mem_finRange _))
  have same : (direct x is).value=is.map (Cycle.choose s) := by
    rw [(direct_spec x is).1]
    apply List.map_congr_left
    intro i _
    simp [s,Cycle.choose]
  rw [same,partial_read is (order.nodup_iff.mpr (List.nodup_finRange _)) s,full,Finset.univ_inter]
  exact ⟨rfl,(direct_spec x is).2.trans (order.length_eq.trans (List.length_finRange ..))⟩

theorem twelve (k : ℕ) (short : k<12) :
    (measured 11 k).calls=265721 ∧ (direct (Vector.replicate 12 true) (List.finRange 12)).calls=12 := by
  exact ⟨(discovered_count 11 k short).2.2,(direct_spec ..).2.trans (List.length_finRange ..)⟩

end PhysicalPnp.ClauseSyndrome.Fallback
