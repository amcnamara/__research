import PhysicalPnp.ClauseSyndromeGroupingScan
import PhysicalPnp.ClauseSyndromeReader

/-! Greedy discovery of bounded-width, jointly promotable syndrome groups.
Original cell labels travel with each group. The remaining cells become
singleton branches for the complete decoder. -/
namespace PhysicalPnp.ClauseSyndrome.Grouping

structure Plan (n : ℕ) where
  rest : List (Fin n)
  accepted : List (List (Fin n))
  tested : ℕ

def Plan.labels (p : Plan n) := p.rest.map ([·]) ++ p.accepted
def Plan.groups (p : Plan n) (cells : Vector (Cell r) n) := materialize cells p.labels

private def addCalls (p : Plan n) (a : ℕ) : Plan n := {p with tested:=p.tested+a}

def run (cells : Vector (Cell r) n) (k : ℕ) : ℕ → List (Fin n) → List (List (Fin n)) → Plan n
  | 0,todo,prev=>⟨todo,prev,0⟩
  | fuel+1,todo,prev=>
    let test := trial cells k todo prev
    match test.value with
    | none=>⟨todo,prev,test.calls⟩
    | some g=>addCalls (run cells k fuel (todo.diff g) (g::prev)) test.calls

def discover (cells : Vector (Cell r) n) (k : ℕ) : Plan n :=
  run cells k n (List.finRange n) []

private theorem split_perm {todo g : List (Fin n)} (sub : g.Sublist todo) :
    ((todo.diff g)++g).Perm todo :=
  List.perm_append_comm.trans (List.subperm_append_diff_self_of_count_le (List.subperm_ext_iff.mp sub.subperm))

private structure Laws (cells : Vector (Cell r) n) (k : ℕ) (todo : List (Fin n))
    (prev : List (List (Fin n))) (p : Plan n) : Prop where
  permutation : (p.rest++p.accepted.flatten).Perm (todo++prev.flatten)
  accepted : certified (materialize cells p.accepted)=true
  sizes : ∀g∈p.accepted,0<g.length ∧ g.length≤k
  stopped : ∀g, Eligible k p.rest g → promotes (context cells p.accepted) (g.map cells.get)=false

private theorem run_laws (cells : Vector (Cell r) n) (k fuel : ℕ) (todo prev)
    (enough : todo.length≤fuel) (good : certified (materialize cells prev)=true)
    (size : ∀g∈prev,0<g.length ∧ g.length≤k) : Laws cells k todo prev (run cells k fuel todo prev) := by
  induction fuel generalizing todo prev with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero enough)
    subst todo
    exact ⟨List.Perm.refl _,good,size,fun g hg=>by
      obtain ⟨sub,pos,_⟩:=hg
      have zero := sub.length_le
      change g.length≤0 at zero
      omega⟩
  | succ f ih =>
    cases h : (trial cells k todo prev).value with
    | none=>exact (by simpa only [run,h] using
        (show Laws cells k todo prev ⟨todo,prev,(trial cells k todo prev).calls⟩ from
          ⟨List.Perm.refl _,good,size,(trial_stuck ..).mp h⟩))
    | some g=>
      obtain ⟨⟨sub,pos,limit⟩,promoted⟩ := trial_hit _ _ _ _ _ h
      have split := split_perm sub
      have len := split.length_eq
      simp only [List.length_append] at len
      have cert : certified (materialize cells (g::prev))=true := Bool.and_eq_true_iff.mpr ⟨good,promoted⟩
      have sizes (x) (hx : x∈g::prev) : 0<x.length ∧ x.length≤k := by
        obtain rfl|mem := List.mem_cons.mp hx
        · exact ⟨pos,limit⟩
        · exact size x mem
      have recd := ih (todo.diff g) (g::prev) (by omega) cert sizes
      have p := recd.permutation.trans (show (todo.diff g ++ (g::prev).flatten).Perm (todo++prev.flatten) by
        simpa only [List.flatten_cons,List.append_assoc] using split.append_right prev.flatten)
      simp only [run,h]
      exact ⟨p,recd.accepted,recd.sizes,recd.stopped⟩

private theorem discovered (cells : Vector (Cell r) n) (k : ℕ) :
    Laws cells k (List.finRange n) [] (discover cells k) :=
  run_laws cells k n _ [] (by simp) rfl (by simp)

theorem permutation (cells : Vector (Cell r) n) (k : ℕ) :
    (discover cells k).labels.flatten.Perm (List.finRange n) := by
  have single (xs : List (Fin n)) : (xs.map ([·])).flatten=xs := by induction xs <;> simp_all
  simpa only [Plan.labels,List.flatten_append,single,List.flatten_nil,List.append_nil] using
    (discovered cells k).permutation

theorem certified_suffix (cells : Vector (Cell r) n) (k : ℕ) :
    certified (materialize cells (discover cells k).accepted)=true := (discovered cells k).accepted

theorem accepted_sizes (cells : Vector (Cell r) n) (k : ℕ) (g)
    (member : g∈(discover cells k).accepted) : 0<g.length ∧ g.length≤k :=
  (discovered cells k).sizes g member

theorem saturated (cells : Vector (Cell r) n) (k : ℕ) (all_ : (discover cells k).rest=[]) :
    (build ((discover cells k).groups cells)).saturated=true := by
  rw [(build_data _).2]
  simpa [Plan.groups,Plan.labels,all_] using certified_suffix cells k

/-- Complete scan exhaustion in the final context, including genuine groups
whose labels are arbitrarily far apart in the current list. -/
theorem stalled (cells : Vector (Cell r) n) (k : ℕ) (g)
    (eligible : Eligible k (discover cells k).rest g) :
    promotes (context cells (discover cells k).accepted) (g.map cells.get)=false :=
  (discovered cells k).stopped g eligible

private theorem run_calls (cells : Vector (Cell r) n) (k fuel : ℕ) (todo prev) (size : todo.length≤n) :
    (run cells k fuel todo prev).tested≤fuel*cap n k := by
  induction fuel generalizing todo prev with
  | zero=>simp [run]
  | succ f ih=>
    have h : (trial cells k todo prev).calls≤cap n k :=
      (seek_calls _ _).trans (candidate_bound k todo size)
    cases hit : (trial cells k todo prev).value with
    | none=>simp only [run,hit,Nat.succ_mul]; omega
    | some g=>
      have shrink := (List.diff_sublist todo g).length_le
      have recd := ih (todo.diff g) (g::prev) (shrink.trans size)
      simp only [run,hit,addCalls,Nat.succ_mul]
      omega

/-- Counts actual calls to the block promotion predicate. Its Gaussian work
per call depends on the syndrome dimension and the tested block size. -/
theorem comparisons (cells : Vector (Cell r) n) (k : ℕ) :
    (discover cells k).tested≤n*(k*(n+1)^k) :=
  run_calls cells k n _ [] (by simp)

theorem decoder (cells : Vector (Cell r) n) (k : ℕ) (s : Signal r) :
    ((build ((discover cells k).groups cells)).run s).isSome=true ↔
      s∈outputs ((discover cells k).groups cells).flatten := complete ..

end PhysicalPnp.ClauseSyndrome.Grouping
