import PhysicalPnp.ClauseCubeMassBound

/-! Disjoint unit clauses double the actual table at every row. Every old
union survives alongside its extension by the new signed variable. -/
namespace PhysicalPnp.ClauseCubeMass.Independent

open Std.Sat

private theorem put_new (s : Key n) (z : ℤ) (T : Table n) (nz : z≠0) (fresh : s∉keys T) :
    put s z T=T++[(s,z)] := by
  induction T with
  | nil=>simp [put,nz]
  | cons p ts ih=>
    obtain ⟨t,w⟩:=p
    have ne : t≠s:=by intro h;apply fresh;simp [keys,h]
    have tail_ : s∉keys ts:=fun h=>fresh (List.mem_cons_of_mem _ h)
    simp [put,ne,ih tail_]

private def extend (veto : Key n) (T : Table n) : Table n :=
  T.map (fun p=>(p.1∪veto,-p.2))

private theorem no_collision (veto : Key n) (T acc : Table n)
    (separate : (keys (acc++extend veto T)).Nodup)
    (live : ∀p∈T,Consistent (p.1∪veto) ∧ p.2≠0) :
    subtractInto veto T acc=acc++extend veto T := by
  induction T generalizing acc with
  | nil=>simp [subtractInto,extend]
  | cons p ts ih=>
    obtain ⟨s,z⟩:=p
    let u:=s∪veto
    have passes:=live (s,z) List.mem_cons_self
    have nd : (keys acc++(u::keys (extend veto ts))).Nodup:=by simpa [keys,extend,u] using separate
    have fresh : u∉keys acc:=fun h=>(List.nodup_append.mp nd).2.2 h List.mem_cons_self
    have next_ : (keys ((acc++[(u,-z)])++extend veto ts)).Nodup:=by simpa [keys,extend,List.append_assoc] using nd
    rw [subtractInto,if_pos passes.1,put_new u (-z) acc (neg_ne_zero.mpr passes.2) fresh]
    rw [ih _ next_ (fun q h=>live q (List.mem_cons_of_mem _ h))]
    simp [extend,u,List.append_assoc]

def units (is : List (Fin n)) : Formula n := is.map (fun i=>[(i,true)])

private theorem from_units (is : List (Fin n)) (s : Key n) (hit : s∈keys (table (units is))) :
    ∀p∈s,p.1∈is ∧ p.2=true := by
  let P : Key n→Prop:=fun u=>∀p∈u,p.1∈is ∧ p.2=true
  have closed : Closed (units is) P := by
    refine ⟨by simp [P],?_⟩
    intro c hc u hu _ p hp
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hc
    rcases Finset.mem_union.mp hp with old|added
    · exact hu p old
    · have eq : p=(i,true):=by simpa using added
      exact eq ▸ ⟨hi,rfl⟩
  obtain ⟨p,h,rfl⟩:=List.mem_map.mp hit
  exact ((table_good _ P closed).2 p h).1

private theorem doubling (is : List (Fin n)) (i : Fin n) (fresh : i∉is) :
    table (units (is++[i]))=table (units is)++extend {(i,true)} (table (units is)) := by
  let T:=table (units is)
  let atom:=(i,true)
  let f:=fun s : Key n=>s∪({atom}:Key n)
  have absent (s : Key n) (h : s∈keys T) : atom∉s:=fun p=>fresh ((from_units is s h atom p).1)
  have remove (s : Key n) (h : s∈keys T) : (f s).erase atom=s := by
    ext p
    by_cases eq:p=atom
    · subst p;simp [absent s h]
    · simp [f,eq]
  have unique : (keys T).Nodup:=(reduced _).1
  have extendKeys : keys (extend {atom} T)=(keys T).map f:=by simp [keys,extend,f,List.map_map,Function.comp_def]
  have distinct : ((keys T).map f).Nodup:=unique.map_on (fun s hs t ht eq=>(remove s hs).symm.trans ((congrArg (fun v : Key n=>v.erase atom) eq).trans (remove t ht)))
  have disjoint : (keys T).Disjoint ((keys T).map f) := by
    intro s hs hx
    obtain ⟨t,_,rfl⟩:=List.mem_map.mp hx
    exact absent _ hs (by simp [f])
  have separate : (keys (T++extend {atom} T)).Nodup := by
    change ((T++extend {atom} T).map Prod.fst).Nodup
    rw [List.map_append]
    change (keys T++keys (extend {atom} T)).Nodup
    rw [extendKeys];exact List.nodup_append.mpr ⟨unique,distinct,disjoint⟩
  have okay (p : Key n×ℤ) (hp : p∈T) : Consistent (p.1∪{atom}) ∧ p.2≠0 := by
    refine ⟨?_,((reduced _).2 p hp).2⟩
    intro j hj
    have even_ : (j,false)∈p.1:=by simpa [atom] using hj
    have h:= (from_units is _ (List.mem_map.mpr ⟨p,hp,rfl⟩) (j,false) even_).2
    contradiction
  have eq : table (units (is++[i]))=subtractInto {atom} T T := by
    simp [table,units,T,step,atom]
  rw [eq];exact no_collision _ T T separate okay

/-- The exponential table belongs to this executable on a CNF with a unique
model and one unit row per different variable. -/
theorem width (is : List (Fin n)) (nd : is.Nodup) : (table (units is)).length=2^is.length := by
  induction is using List.reverseRecOn with
  | nil=>rfl
  | append_singleton is i ih=>
    have prev := (List.nodup_append.mp nd)
    have absent : i∉is:=fun h=>prev.2.2 h List.mem_cons_self
    rw [doubling is i absent,List.length_append,List.length_append,extend,List.length_map,ih prev.1]
    simp [pow_succ];omega

theorem exact (n : ℕ) : (table (units (List.finRange n))).length=2^n := by
  simpa using width (List.finRange n) (List.nodup_finRange n)

theorem eval_iff (x : Bits n) : (units (List.finRange n)).eval x=true ↔ ∀i,x i=true := by
  change (units (List.finRange n)).all (CNF.Clause.eval x)=true ↔ _
  simp [units,List.all_eq_true,CNF.Clause.eval]

end PhysicalPnp.ClauseCubeMass.Independent
