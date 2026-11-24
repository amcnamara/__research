import Mathlib.Data.List.MinMax
import PhysicalPnp.ClauseFrontierForestCounts

/-! Prim's maximum-weight spanning tree, in a rooted order suitable for a
Hunter bound. An edge is (new vertex, earlier parent). Equal weights may
select any maximizing pair. Distinct list entries can name equal clauses. -/

namespace PhysicalPnp.ClauseHunter

abbrev Edge (V : Type*) := V × V
abbrev Link (V : Type*) := V × Option V

def cut (inside outside : List V) : List (Edge V) :=
  outside.flatMap (fun a => inside.map (fun p => (a,p)))

@[simp] theorem mem_cut (a p : V) (inside outside : List V) :
    (a,p) ∈ cut inside outside ↔ a∈outside ∧ p∈inside := by simp [cut]

def pick (w : V→V→ℕ) (inside outside : List V) :=
  (cut inside outside).argmax (fun e => w e.1 e.2)

theorem pick_spec (w : V→V→ℕ) (inside outside : List V) (a p : V)
    (found : pick w inside outside=some (a,p)) :
    a∈outside ∧ p∈inside ∧ ∀ j∈outside, ∀ k∈inside, w j k ≤ w a p := by
  have h : (a,p)∈(cut inside outside).argmax (fun e => w e.1 e.2) := found
  obtain ⟨ha,hp⟩ := (mem_cut ..).mp (List.argmax_mem h)
  exact ⟨ha,hp,fun j hm k hk =>
    List.le_of_mem_argmax ((mem_cut j k inside outside).mpr ⟨hm,hk⟩) h⟩

variable [DecidableEq V]

def grow (w : V→V→ℕ) : ℕ → List V → List V → List (Edge V)
  | 0,_,_ => []
  | k+1,inside,outside =>
    match pick w inside outside with
    | none => []
    | some (a,p) => (a,p)::grow w k (a::inside) (outside.erase a)

/-- Each selected edge maximizes all edges crossing the current cut. -/
inductive PrimRun (w : V→V→ℕ) : List V → List V → List (Edge V) → Prop
  | done (seen) : PrimRun w seen [] []
  | step {seen todo a p edges} (outside : a∈todo) (inside : p∈seen)
      (maximal : ∀ j∈todo, ∀ k∈seen, w j k ≤ w a p)
      (next : PrimRun w (a::seen) (todo.erase a) edges) :
      PrimRun w seen todo ((a,p)::edges)

theorem grow_run (w : V→V→ℕ) (k : ℕ) (seen todo : List V) (root : seen≠[]) (room : todo.length≤k) :
    PrimRun w seen todo (grow w k seen todo) := by
  induction k generalizing seen todo with
  | zero =>
    have empty : todo=[] := List.length_eq_zero_iff.mp (by omega)
    subst todo; exact .done _
  | succ k ih =>
    cases found : pick w seen todo with
    | none =>
      have no : cut seen todo=[] := List.argmax_eq_none.mp found
      have empty : todo=[] := by
        by_contra nonempty
        obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ nonempty
        obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ root
        have present := (mem_cut a p seen todo).mpr ⟨ha,hp⟩
        simp [no] at present
      rw [grow,found,empty]; exact .done _
    | some pair =>
      obtain ⟨a,p⟩ := pair
      obtain ⟨outside,inside,maximal⟩ := pick_spec _ _ _ _ _ found
      rw [grow,found]
      apply PrimRun.step outside inside maximal
      exact ih _ _ (by simp) (by rw [List.length_erase_of_mem outside]; omega)

def attach (prefix_ : List (Link V)) (es : List (Edge V)) :=
  es.foldl (fun prev e => (e.1,some e.2)::prev) prefix_

/-- In the final list each parent occurs later. The root has no parent. -/
def Legal : List (Link A) → Prop
  | [] => True
  | (_,p)::rest => (∀ j∈p, j∈rest.map Prod.fst) ∧ Legal rest

theorem attached {w : V→V→ℕ} {seen todo : List V} {es} (ok : PrimRun w seen todo es)
    (prev : List (Link V)) (valid : Legal prev) (names : prev.map Prod.fst=seen) :
    Legal (attach prev es) ∧ ((attach prev es).map Prod.fst).Perm (seen++todo) := by
  induction ok generalizing prev with
  | done =>
    simp [attach,names,valid]
  | @step seen todo a p edges outside inside maximal next ih =>
    have good : Legal ((a,some p)::prev) := ⟨by simpa [names] using inside,valid⟩
    obtain ⟨legal,order⟩ := ih ((a,some p)::prev) good (by simp [names])
    refine ⟨legal,order.trans ?_⟩
    exact List.perm_middle.symm.trans ((List.perm_cons_erase outside).symm.append_left seen)

def tree (w : V→V→ℕ) : List V → List (Link V)
  | [] => []
  | r::rs => attach [(r,none)] (grow w rs.length [r] rs)

theorem tree_spec (w : V→V→ℕ) (vs : List V) :
    Legal (tree w vs) ∧ ((tree w vs).map Prod.fst).Perm vs := by
  cases vs with
  | nil => exact ⟨trivial,.nil⟩
  | cons r rs =>
    exact attached (grow_run w rs.length [r] rs (by simp) le_rfl) [(r,none)]
      ⟨by simp,trivial⟩ rfl

def relink (f : V→A) (e : Link V) : Link A := (f e.1,e.2.map f)

omit [DecidableEq V] in
theorem legal_map (f : V→A) (ls : List (Link V)) (h : Legal ls) : Legal (ls.map (relink f)) := by
  induction ls with
  | nil => trivial
  | cons e ls ih =>
    rcases e with ⟨a,p⟩
    refine ⟨?_,ih h.2⟩
    intro j mem
    cases p with
    | none => simp [relink] at mem
    | some v =>
      have eq : f v=j := by simpa [relink] using mem
      subst j
      obtain ⟨l,present,eq⟩ := List.mem_map.mp (h.1 v rfl)
      exact List.mem_map.mpr ⟨relink f l,List.mem_map.mpr ⟨l,present,rfl⟩,congrArg f eq⟩

end PhysicalPnp.ClauseHunter
