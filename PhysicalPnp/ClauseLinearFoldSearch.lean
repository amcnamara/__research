import PhysicalPnp.ClauseLinearFold
import Mathlib.Data.List.Permutation
import Mathlib.Tactic.FinCases

/-! Infer all seven roles from four ordered readings of actual ternary clauses.
The two rows for external literal zero contain all four private names. The
private pairs (1,2) and (0,2) then identify external literals one and two.
Every successful inference is checked against the entire public file. -/
namespace PhysicalPnp.ClauseLinearFold

open LocalReferenceSpin (Formula)

structure Reading (n : ℕ) where
  head : Lit n
  left : Lit n
  right : Lit n

def Reading.list (r : Reading n) : Clause n := [r.head,r.left,r.right]

def readThree : Clause n → Option (Reading n)
  | [a,b,c] => some ⟨a,b,c⟩
  | _ => none

def orientations (c : Clause n) : List (Reading n) :=
  if c.length=3 then c.permutations.filterMap readThree else []

def readings (F : Formula n) := F.flatMap orientations

theorem oriented (r : Reading n) (c : Clause n) (permuted : r.list.Perm c) : r∈orientations c := by
  have three : c.length=3 := permuted.length_eq.symm
  rw [orientations,if_pos three]
  exact List.mem_filterMap.mpr ⟨r.list,List.mem_permutations.mpr permuted,rfl⟩

theorem orientation_count (c : Clause n) : (orientations c).length≤6 := by
  by_cases h : c.length=3
  · simp only [orientations,if_pos h]
    apply (List.length_filterMap_le ..).trans
    rw [List.length_permutations,h]; decide
  · simp [orientations,h]

theorem readings_count (F : Formula n) : (readings F).length≤6*F.length := by
  induction F with
  | nil => simp [readings]
  | cons c F ih =>
    change ((orientations c)++(readings F)).length≤_
    simp only [List.length_append,List.length_cons,Nat.mul_succ]
    exact (Nat.add_le_add (orientation_count c) ih).trans_eq (Nat.add_comm ..)

def seed (r : Reading n) := !(r.left.2) && r.right.2

def middle (a c b : Reading n) := b.left==(a.right.1,false) && b.right==(c.left.1,true)
def lastPair (a c d : Reading n) := d.left==(a.left.1,true) && d.right==(c.left.1,true)

def propose (a c b d : Reading n) : Pattern n :=
  ⟨![a.head,b.head,d.head],![a.left.1,a.right.1,c.left.1,c.right.1]⟩

def finish (F : Formula n) (a c b d : Reading n) : Option (Pattern n) :=
  if lastPair a c d then let p:=propose a c b d; if check F p then some p else none else none

def nextB (F : Formula n) (rs : List (Reading n)) (a c b : Reading n) :=
  if middle a c b then rs.findSome? (finish F a c b) else none

def nextC (F : Formula n) (rs : List (Reading n)) (a c : Reading n) :=
  if a.head==c.head then rs.findSome? (nextB F rs a c) else none

def discover (F : Formula n) : Option (Pattern n) :=
  let rs := readings F
  let seeds := rs.filter seed
  seeds.findSome? (fun a=>seeds.findSome? (nextC F rs a))

theorem found {F : Formula n} {p : Pattern n} (hit : discover F=some p) : check F p=true := by
  obtain ⟨a,_,one⟩ := List.exists_of_findSome?_eq_some hit
  obtain ⟨c,_,two⟩ := List.exists_of_findSome?_eq_some one
  unfold nextC at two
  split at two
  · obtain ⟨b,_,three⟩ := List.exists_of_findSome?_eq_some two
    unfold nextB at three
    split at three
    · obtain ⟨d,_,four⟩ := List.exists_of_findSome?_eq_some three
      unfold finish at four
      split at four <;> try contradiction
      dsimp only at four
      split at four <;> try contradiction
      obtain rfl := Option.some.inj four
      assumption
    · contradiction
  · contradiction

private def expected (p : Pattern n) (j : Fin 6) : Reading n :=
  ⟨p.external (ClauseLinearForcer.port j),
   (p.hidden (ClauseLinearForcer.first j).1,(ClauseLinearForcer.first j).2),
   (p.hidden (ClauseLinearForcer.second j).1,(ClauseLinearForcer.second j).2)⟩

private theorem expected_mem (F : Formula n) (p : Pattern n) (valid : check F p=true) (j : Fin 6) :
    expected p j∈readings F := by
  have insideRow : (expected p j).list∈rows p := List.mem_map.mpr
    ⟨_,List.mem_ofFn.mpr ⟨j,rfl⟩,rfl⟩
  obtain ⟨c,hc,match_⟩ := ((check_iff ..).mp valid).2.2.1 _ insideRow
  exact List.mem_flatMap.mpr ⟨c,(List.mem_filter.mp hc).1,oriented _ _ (sameRow_perm match_)⟩

private theorem reconstruct (p : Pattern n) : propose (expected p 0) (expected p 2) (expected p 1) (expected p 4)=p := by
  obtain ⟨e,h⟩ := p
  unfold propose
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- Every valid embedded pattern in an arbitrarily ordered input gives a
successful search. A different valid pattern can occur earlier in the file. -/
theorem complete (F : Formula n) (p : Pattern n) (valid : check F p=true) : (discover F).isSome=true := by
  let a := expected p 0
  let c := expected p 2
  let b := expected p 1
  let d := expected p 4
  have sa : seed a=true := rfl
  have sc : seed c=true := rfl
  have h : a.head=c.head := rfl
  have mid : middle a c b=true := by simp [middle,b,c,a,expected,ClauseLinearForcer.first,ClauseLinearForcer.second]
  have end_ : lastPair a c d=true := by simp [lastPair,d,c,a,expected,ClauseLinearForcer.first,ClauseLinearForcer.second]
  apply List.findSome?_isSome_iff.mpr
  refine ⟨a,List.mem_filter.mpr ⟨expected_mem F p valid 0,sa⟩,List.findSome?_isSome_iff.mpr ?_⟩
  refine ⟨c,List.mem_filter.mpr ⟨expected_mem F p valid 2,sc⟩,?_⟩
  simp only [nextC,h,beq_self_eq_true,ite_true]
  apply List.findSome?_isSome_iff.mpr
  refine ⟨b,expected_mem F p valid 1,?_⟩
  simp only [nextB,mid,ite_true]
  apply List.findSome?_isSome_iff.mpr
  refine ⟨d,expected_mem F p valid 4,?_⟩
  simp [finish,end_,a,c,b,d,reconstruct,valid]

theorem detects_iff (F : Formula n) : (discover F).isSome=true ↔ ∃p,check F p=true :=
  ⟨fun ok=>by obtain ⟨p,hit⟩ := Option.isSome_iff_exists.mp ok; exact ⟨p,found hit⟩,
   fun ⟨p,h⟩=>complete F p h⟩

end PhysicalPnp.ClauseLinearFold
