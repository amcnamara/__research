import PhysicalPnp.TourSwitchBranch

/-! Cost of the full branching tree with short-circuit success. The
input conversion is charged separately so callers can use already
numbered dense tables, or specify the cost of reading their permutation
representations. -/
namespace PhysicalPnp.TourSwitchBranch
open TourSwitchMerge

/-- An enabled factor uses two indexed reads and one write for each of
the n table entries. Eight further operations cover branching and the
answer flag. -/
def nodeBound (n : ℕ) := 3*n+8

theorem search_work (v : Table n) (small : List (Pair n)) (tabs : List (Table n)) :
    (search v small tabs).work+nodeBound n ≤ 2^tabs.length*(leafBound n small.length+nodeBound n) := by
  induction tabs generalizing v with
  | nil=>
    simpa [search] using Nat.add_le_add_right (leaf_work v small) (nodeBound n)
  | cons q qs ih=>
    have left:=ih v
    have right:=ih (compose v q)
    have double : 2^(qs.length+1)*(leafBound n small.length+nodeBound n)=
        2^qs.length*(leafBound n small.length+nodeBound n)+
        2^qs.length*(leafBound n small.length+nodeBound n) := by rw [pow_succ]; ring
    rw [List.length_cons,double]
    cases off : (search v small qs).value with
    | none=>
      simp only [search,off]
      unfold nodeBound at *
      omega
    | some w=>
      simp only [search,off]
      unfold nodeBound at *
      omega

theorem work_bound (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n)) :
    (report p large small).work ≤ 2^large.length*(leafBound n small.length+nodeBound n)+
        (2*n+2)*(large.length+1)+3 := by
  have h:=search_work (initial p) small (large.map initial)
  rw [List.length_map] at h
  change (search (initial p) small (large.map initial)).work+(2*n+2)*(large.length+1)+3≤_
  omega

private theorem table_unique {v : Table n} {p : Permutation n} (h : Stores v p) : v=initial p :=
  Vector.ext (fun i hi=>(h ⟨i,hi⟩).trans ((initial_stores p ⟨i,hi⟩).symm))

private theorem tables_unique {large : List (Permutation n)} {tabs : List (Table n)}
    (h : List.Forall₂ Stores tabs large) : tabs=large.map initial := by
  induction h with
  | nil=>rfl
  | cons a _ ih=>simp [table_unique a,ih]

/-- A caller with public dense tables can execute search directly. The
permutations in the correctness hypotheses incur no run-time evaluations. -/
theorem table_complete (v : Table n) (tabs : List (Table n)) (small : List (Pair n))
    (p : Permutation n) (large : List (Permutation n)) (base : Stores v p)
    (factors : List.Forall₂ Stores tabs large) :
    (search v small tabs).value.isSome=true ↔ Possible p large small := by
  rw [table_unique base,tables_unique factors]
  exact complete p large small

theorem table_sound (v : Table n) (tabs : List (Table n)) (small : List (Pair n))
    (p : Permutation n) (large : List (Permutation n)) (base : Stores v p)
    (factors : List.Forall₂ Stores tabs large) (w : Witness n)
    (hit : (search v small tabs).value=some w) : Valid p large small w := by
  rw [tables_unique factors] at hit
  exact search_sound p v base large small w hit

/-- Extra time beyond each already charged unit lookup when reading the
base permutation and all input factors. A cost cap per lookup is public. -/
def workWithLookup (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n))
    (extra : ℕ) := (report p large small).work+n*(large.length+1)*extra

theorem priced_bound (p : Permutation n) (large : List (Permutation n)) (small : List (Pair n)) (extra : ℕ) :
    workWithLookup p large small extra ≤ 2^large.length*(leafBound n small.length+nodeBound n)+
        (2*n+2)*(large.length+1)+3+n*(large.length+1)*extra :=
  Nat.add_le_add_right (work_bound p large small) _

end PhysicalPnp.TourSwitchBranch
