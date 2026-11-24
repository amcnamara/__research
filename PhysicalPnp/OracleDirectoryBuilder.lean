import PhysicalPnp.OracleDirectoryQueries

/-! A value-producing adaptive query tree constructs the actual directory.
The number of input-oracle queries is worst-case sharp, including for the
whole file jointly. -/

namespace PhysicalPnp.OracleDirectory

open OraclePhysical (Oracle Sparse slice)

private def rowData (n : ℕ) : Option Word→Word
  | some w=>true::w
  | none=>false::List.replicate n false

private def search (finish : Option Word→Builder) : List Word→Builder
  | []=>finish none
  | w::ws=>.ask w (fun b=>if b then finish (some w) else search finish ws)

private theorem search_data (finish : Option Word→Builder) (ws : List Word) (A : Oracle) :
    (search finish ws).data A=(finish (ws.find? A)).data A := by
  induction ws with
  | nil=>rfl
  | cons w ws ih=>cases h : A w <;> simp [search,Builder.data,List.find?_cons,h,ih]

private theorem search_cost (finish : Option Word→Builder) (ws : List Word) (A : Oracle) :
    ((search finish ws).visits A).length≤ws.length+((finish (ws.find? A)).visits A).length := by
  induction ws with
  | nil=>simp [search]
  | cons w ws ih=>cases h : A w <;> simp [search,Builder.visits,List.find?_cons,h] <;> omega

private def buildRows : ℕ→(Word→Builder)→Builder
  | 0,finish=>finish []
  | k+1,finish=>buildRows k (fun earlier=>
      search (fun hit=>finish (earlier++rowData k hit)) (addresses k))

def construct (N : ℕ) : Builder := buildRows (N+1) .output

private theorem build_data (k : ℕ) (finish : Word→Builder) (A : Oracle) :
    (buildRows k finish).data A=(finish (firstRows A k)).data A := by
  induction k generalizing finish with
  | zero=>rfl
  | succ k ih=>rw [buildRows,ih,search_data]; rfl

private theorem build_cost (k : ℕ) (finish : Word→Builder) (A : Oracle) :
    ((buildRows k finish).visits A).length+1≤2^k+((finish (firstRows A k)).visits A).length := by
  induction k generalizing finish with
  | zero=>simp [buildRows,firstRows,Nat.add_comm]
  | succ k ih=>
    let gather := fun earlier=>search (fun hit=>finish (earlier++rowData k hit)) (addresses k)
    have previous := ih gather
    have current := search_cost (fun hit=>finish (firstRows A k++rowData k hit)) (addresses k) A
    rw [addresses_length] at current
    change ((gather (firstRows A k)).visits A).length≤2^k+((finish (firstRows A (k+1))).visits A).length at current
    change ((buildRows k gather).visits A).length+1≤_
    rw [pow_succ]
    omega

theorem construct_exact (N : ℕ) (A : Oracle) : (construct N).data A=file A N := build_data _ _ _

theorem construct_bound (N : ℕ) (A : Oracle) : ((construct N).visits A).length≤2^(N+1)-1 := by
  have b := build_cost (N+1) .output A
  change ((construct N).visits A).length+1≤2^(N+1)+0 at b
  omega

theorem construct_empty_cost (N : ℕ) : ((construct N).visits empty).length=2^(N+1)-1 :=
  Nat.le_antisymm (construct_bound N empty)
    (construction_cost (construct N) N (fun A _ n h=>by rw [construct_exact]; exact flag_at A N n h))

end PhysicalPnp.OracleDirectory
