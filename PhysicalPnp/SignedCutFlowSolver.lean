import PhysicalPnp.SignedCutFlowSearch

/-! A primal and dual unit-network solution by integral path augmentation.
The counters count record eligibility and path-membership probes actually made. -/
namespace PhysicalPnp.SignedCutFlow

def ofRecords (records : Vector (Fin n × Fin n) m) : Digraph n m where
  tail e := (read records e).1
  head e := (read records e).2

def store (G : Digraph n m) : Digraph n m :=
  ofRecords (Vector.ofFn fun e => (G.tail e, G.head e))

@[simp] theorem store_eq (G : Digraph n m) : store G = G := by
  cases G
  simp [store, ofRecords]

private theorem found_mem (e : Fin m) (p : List (Fin m)) :
    (firstProbe (fun i => decide (i=e)) p).1.isSome = decide (e ∈ p) := by
  induction p with
  | nil => rfl
  | cons i p ih =>
    by_cases eq : i=e
    · subst i; simp [firstProbe]
    · have rev : e ≠ i := Ne.symm eq
      simp [firstProbe, eq, rev, ih]

/-- Construct the new flow and meter the membership comparisons made in it. -/
def updateReport (f : Flow m) (p : List (Fin m)) : Flow m × ℕ :=
  let hits := Vector.ofFn fun e : Fin m => firstProbe (fun i => decide (i=e)) p
  (Vector.ofFn (fun e => if (read hits e).1.isSome then !(read f e) else read f e),
    ∑ e, (read hits e).2)

theorem update_flow (f : Flow m) (p : List (Fin m)) : (updateReport f p).1 = augment f p := by
  ext i hi
  simp [updateReport, augment, found_mem]

theorem update_probes (f : Flow m) (p : List (Fin m)) : (updateReport f p).2 ≤ m*p.length := by
  calc
    _ ≤ ∑ _e : Fin m, p.length := Finset.sum_le_sum fun e _ => by
      simpa only [read_ofFn] using firstProbe_le (fun i => decide (i=e)) p
    _ = _ := by simp

structure Result (n m : ℕ) where
  side : Side n
  flow : Flow m
  value : ℕ
  searches : ℕ
  edgeProbes : ℕ
  insertions : ℕ
  pathProbes : ℕ

def finish (f : Flow m) (value : ℕ) (r : Search n m) : Result n m :=
  ⟨seen r.table, f, value, 1, r.probes, r.inserts, 0⟩

def accumulate (r : Search n m) (pathCost : ℕ) (next : Result n m) : Result n m :=
  {next with
    searches := next.searches + 1
    edgeProbes := r.probes + next.edgeProbes
    insertions := r.inserts + next.insertions
    pathProbes := pathCost + next.pathProbes}

def run (G : Digraph n m) (s t : Fin n) : ℕ → Flow m → ℕ → Result n m
  | 0, f, value => finish f value (search G f s)
  | fuel+1, f, value =>
    let r := search G f s
    match read r.table t with
    | none => finish f value r
    | some p =>
      let update := updateReport f p
      accumulate r update.2 (run G s t fuel update.1 (value+1))

structure Certificate (G : Digraph n m) (s t : Fin n) (out : Result n m) : Prop where
  source : out.side s = true
  sink : out.side t = false
  feasible : Valid G out.flow s t out.value
  tight : cap G out.side = out.value

structure Budget (start fuel : ℕ) (out : Result n m) : Prop where
  count : out.searches + start = out.value + 1
  value : out.value ≤ start + fuel
  edges : out.edgeProbes ≤ (fuel+1)*(n*m)
  writes : out.insertions ≤ (fuel+1)*n
  paths : out.pathProbes ≤ fuel*(m*m)

private theorem finish_cert (G : Digraph n m) (f : Flow m) (s t : Fin n) (z : ℕ)
    (valid : Valid G f s t z) (no : read (search G f s).table t = none) :
    Certificate G s t (finish f z (search G f s)) := by
  obtain ⟨good, closed, _⟩ := search_spec G f s
  have ht : seen (search G f s).table t = false := by simp [seen, no]
  refine ⟨good.root, ht, valid, ?_⟩
  have eq := saturated G f _ closed
  rw [valid] at eq
  simpa [finish, jump, bit, good.root, ht] using eq.symm

private theorem finish_budget (f : Flow m) (z fuel : ℕ) (r : Search n m)
    (probes : r.probes ≤ n*m) (inserts : r.inserts ≤ n) : Budget z fuel (finish f z r) := by
  constructor <;> simp only [finish, Nat.succ_mul] <;> omega

private theorem accumulate_budget (z fuel : ℕ) (r : Search n m) (work : ℕ) (out : Result n m)
    (probes : r.probes ≤ n*m) (inserts : r.inserts ≤ n) (pwork : work ≤ m*m)
    (prev : Budget (z+1) fuel out) : Budget z (fuel+1) (accumulate r work out) := by
  obtain ⟨count, value, edges, writes, paths⟩ := prev
  constructor <;> simp only [accumulate, Nat.succ_mul] at * <;> omega

theorem run_spec (G : Digraph n m) (s t : Fin n) (ne : s ≠ t) (fuel : ℕ) (f : Flow m) (z : ℕ)
    (valid : Valid G f s t z) (enough : m ≤ z+fuel) :
    Certificate G s t (run G s t fuel f z) ∧ Budget z fuel (run G s t fuel f z) := by
  induction fuel generalizing f z with
  | zero =>
    obtain ⟨good, _, probes, inserts⟩ := search_spec G f s
    have no : read (search G f s).table t = none := by
      cases hit : read (search G f s).table t with
      | none => rfl
      | some p =>
        have path := (good.record t p hit).1
        have bound := value_le_records G _ ne (valid_augment G f valid path.value)
        omega
    exact ⟨finish_cert G f s t z valid no, finish_budget _ _ _ _ probes inserts⟩
  | succ fuel ih =>
    obtain ⟨good, _, probes, inserts⟩ := search_spec G f s
    cases hit : read (search G f s).table t with
    | none =>
      simpa only [run, hit] using
        And.intro (finish_cert G f s t z valid hit) (finish_budget f z (fuel+1) _ probes inserts)
    | some p =>
      have path := (good.record t p hit).1
      have next : Valid G (updateReport f p).1 s t (z+1) := by
        rw [update_flow]
        exact valid_augment G f valid path.value
      obtain ⟨cert, cost⟩ := ih _ (z+1) next (by omega)
      have pwork := (update_probes f p).trans (Nat.mul_le_mul_left m path.length_le)
      simp only [run, hit]
      exact ⟨⟨cert.source, cert.sink, cert.feasible, cert.tight⟩,
        accumulate_budget _ _ _ _ _ probes inserts pwork cost⟩

def solve (G : Digraph n m) (s t : Fin n) : Result n m := run (store G) s t m (empty m) 0

theorem solve_spec (G : Digraph n m) (s t : Fin n) (ne : s ≠ t) :
    Certificate G s t (solve G s t) ∧ Budget 0 m (solve G s t) := by
  simpa only [solve, store_eq] using run_spec G s t ne m (empty m) 0 (valid_empty G s t) (by simp)

theorem minimum_cut (G : Digraph n m) (s t : Fin n) (ne : s ≠ t) (q : Side n)
    (hs : q s = true) (ht : q t = false) : cap G (solve G s t).side ≤ cap G q := by
  obtain ⟨cert, _⟩ := solve_spec G s t ne
  rw [cert.tight]
  exact value_le _ _ _ _ cert.feasible q hs ht

theorem maximum_flow (G : Digraph n m) (s t : Fin n) (ne : s ≠ t) (g : Flow m) {value : ℕ}
    (valid : Valid G g s t value) : value ≤ (solve G s t).value := by
  have cert := (solve_spec G s t ne).1
  exact (value_le _ _ _ _ valid _ cert.source cert.sink).trans_eq cert.tight

/-- Combined bound for the two measured probe loops. Finite endpoint tables
are materialized once and the flow is a vector with one bit per record. -/
theorem probe_bound (G : Digraph n m) (s t : Fin n) (ne : s ≠ t) :
    (solve G s t).edgeProbes + (solve G s t).pathProbes ≤ (m+1)*(n*m) + m*(m*m) :=
  Nat.add_le_add (solve_spec G s t ne).2.edges (solve_spec G s t ne).2.paths

end PhysicalPnp.SignedCutFlow
