import PhysicalPnp.ParityMinimumBudgetSupports

/-! Bounded-cost syndrome feasibility on sparse supports. Cache every input
weight, column and target coordinate once. Per visited support with j items
the test adds j weights, combines at most j bits at each of the k output
coordinates, and compares at most k target coordinates. -/
namespace PhysicalPnp.ParityMinimumBudget

open ParityMinimum (Bits Result syndrome cost)

structure Cache (t k : ℕ) where
  columns : Vector (Vector Bool k) t
  weights : Vector ℕ t
  target : Vector Bool k

def store (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) : Cache t k :=
  ⟨Vector.ofFn (fun i=>Vector.ofFn (c i)),Vector.ofFn w,Vector.ofFn y⟩

def test (C : Cache t k) (B : ℕ) (s : List (Fin t)) : Bool :=
  let price := sumWeight (fun i=>C.weights[i.val]) s
  if price≤B then Vector.ofFn (sumColumns (fun i j=>C.columns[i.val][j.val]) s)==C.target else false

theorem test_iff (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (B : ℕ) (s : List (Fin t)) :
    test (store c w y) B s=true ↔ sumWeight w s≤B ∧ sumColumns c s=y := by
  simp only [test,store,Vector.getElem_ofFn,Fin.eta]
  by_cases h : sumWeight w s≤B
  · simp only [h,if_true,beq_iff_eq,true_and]
    exact ⟨fun eq=>funext (fun i=>by simpa using congrArg (fun q : Vector Bool k=>q[i.val]) eq),congrArg Vector.ofFn⟩
  · simp [h]

def scan (check : α→Bool) : List α→Option α × ℕ
  | [] => (none,0)
  | s::tail =>
    if check s then (some s,1) else
      let later := scan check tail
      (later.1,later.2+1)

theorem scan_spec (check : α→Bool) (l : List α) :
    (scan check l).1=l.find? check ∧ (scan check l).2≤l.length := by
  induction l with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons s l ih =>
    cases v : check s <;> simp [scan,List.find?_cons,v,ih]

def pack (w : Fin t→ℕ) (s : List (Fin t)) : Result t :=
  ⟨sumWeight w s,List.ofFn (mask s),by simp⟩

theorem pack_read (w : Fin t→ℕ) (s : List (Fin t)) : (pack w s).read=mask s := by
  funext i; simp [Result.read,pack]

/-- The second output counts the number of candidate tests actually executed.
Construct a dense Boolean witness only once, when a support passes. -/
def report (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (B : ℕ) : Option (Result t) × ℕ :=
  let C := store c w y
  let found := scan (test C B) (candidates t B)
  (found.1.map (pack (fun i=>C.weights[i.val])),found.2)

def search (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) (B : ℕ) :=
  (report column weight target B).1

theorem search_eq (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (B : ℕ) :
    search c w y B=((candidates t B).find? (test (store c w y) B)).map (pack w) := by
  simp [search,report,scan_spec,store]

theorem sound (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) (B : ℕ) (r : Result t)
    (hit : search column weight target B=some r) :
    syndrome column r.read=target ∧ r.cost=cost weight r.read ∧ r.cost≤B := by
  rw [search_eq] at hit
  obtain ⟨s,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨sub,_⟩ := (mem_candidates _).mp (List.mem_of_find?_eq_some found)
  obtain ⟨price,parity⟩ := (test_iff ..).mp (List.find?_some found)
  rw [pack_read,←columns_active,←weight_active,active_mask s sub]
  exact ⟨parity,rfl,price⟩

/-- Positivity of each item weight implies every affordable selection has
at most B items. Soundness requires no positivity assumption. -/
theorem complete (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) (B : ℕ)
    (positive : ∀ i,0<weight i) (e : Bits t) (feasible : syndrome column e=target)
    (affordable : cost weight e≤B) : ∃ r,search column weight target B=some r := by
  let s := active e
  have candidate : s∈candidates t B := (mem_candidates _).mpr
    ⟨List.filter_sublist,(active_length weight positive e).trans affordable⟩
  have passes : test (store column weight target) B s=true := (test_iff ..).mpr
    ⟨by simpa only [s,weight_active] using affordable,by simpa only [s,columns_active] using feasible⟩
  rw [search_eq]
  cases h : (candidates t B).find? (test (store column weight target) B) with
  | none => exact ((List.find?_eq_none.mp h s candidate) passes).elim
  | some q => exact ⟨pack weight q,rfl⟩

theorem exists_iff (column : Fin t→Bits k) (weight : Fin t→ℕ) (target : Bits k) (B : ℕ)
    (positive : ∀ i,0<weight i) :
    (∃ r,search column weight target B=some r) ↔ ∃ e,syndrome column e=target ∧ cost weight e≤B := by
  constructor
  · rintro ⟨r,hit⟩
    obtain ⟨valid,price,small⟩ := sound column weight target B r hit
    exact ⟨r.read,valid,price ▸ small⟩
  · rintro ⟨e,valid,small⟩
    exact complete column weight target B positive e valid small

theorem visits (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) (B : ℕ) :
    (report c w y B).2≤(candidates t B).length := (scan_spec (test (store c w y) B) (candidates t B)).2

theorem zero_visits (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) :
    (report c w y 0).2=1 := by
  simp only [report,zero_candidates,scan]
  cases test (store c w y) 0 [] <;> rfl

theorem one_visits (c : Fin t→Bits k) (w : Fin t→ℕ) (y : Bits k) :
    (report c w y 1).2≤t+1 := (visits c w y 1).trans_eq (one_count t)

end PhysicalPnp.ParityMinimumBudget
