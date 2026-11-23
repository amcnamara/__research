import PhysicalPnp.IsingSyndrome

/-! Strictly materialized dynamic programming on the k fundamental cycle parities
and the requested Hamming weight. -/
namespace PhysicalPnp.IsingSyndrome

open Frontier (Meter Table)

def shift (s : Bits k) (column : Vector Bool k) : Bits k := fun i => s i ^^ column[i.val]

/-- Pending parities and a chosen vector of tree errors determine every violated chord. -/
def Code.cost (C : Code k n) (s : Bits k) (e : Bits n) : ℕ :=
  hamming e + hamming (fun i => s i ^^ C.residual e i)

def Code.multiplicity (C : Code k n) (s : Bits k) (b : ℕ) :=
  ∑ e : Bits n, if C.cost s e = b then 1 else 0

private theorem cost_cons (C : Code k n) (col : Vector Bool k) (s : Bits k) (e : Bits n) (v : Bool) :
    (Code.step col C).cost s (Fin.cons v e) =
      (if v then 1 else 0) + C.cost (if v then shift s col else s) e := by
  cases v <;> simp [Code.cost, Code.residual, hamming_cons, shift, Bool.xor_assoc,
    Bool.xor_left_comm, Bool.xor_comm, Nat.add_assoc]

private theorem multiplicity_step (C : Code k n) (col : Vector Bool k) (s : Bits k) (b : ℕ) :
    (Code.step col C).multiplicity s b = C.multiplicity s b +
      (if b=0 then 0 else C.multiplicity (shift s col) (b-1)) := by
  let f (e : Bits (n+1)) : ℕ := if (Code.step col C).cost s e = b then 1 else 0
  change ∑ e : Bits (n+1), f e = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool, add_comm]
  change (∑ e : Bits n, if (Code.step col C).cost s (Fin.cons false e)=b then 1 else 0) +
    (∑ e : Bits n, if (Code.step col C).cost s (Fin.cons true e)=b then 1 else 0) = _
  simp only [cost_cons, Bool.false_eq_true, if_false, if_true, zero_add]
  by_cases h : b=0
  · simp [h, Code.multiplicity]
  · simp only [h, if_false, Code.multiplicity]
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    simp only [show 1+C.cost (shift s col) e = b ↔ C.cost (shift s col) e=b-1 by omega]

abbrev Bank (k b : ℕ) := Vector (Table k) (b+1)

/-- Materialize every budget row once. The ledger includes the output vectors and row pointers. -/
def buildBank {k b : ℕ} (make : Fin (b+1) → Meter (Table k)) : Meter (Bank k b) :=
  let rows := Vector.ofFn make
  ⟨rows.map (·.value), (∑ j : Fin (b+1), rows[j.val].work) + 3*(b+1)+1⟩

private theorem bank_get (make : Fin (b+1) → Meter (Table k)) (j : Fin (b+1)) :
    (buildBank make).value[j.val] = (make j).value := by
  simp [buildBank]

private theorem bank_work (make : Fin (b+1) → Meter (Table k)) {lim : ℕ} (h : ∀ j, (make j).work ≤ lim) :
    (buildBank make).work ≤ (b+1)*(lim+3)+1 := by
  have s := Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin (b+1)) _ => h j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s
  simp [buildBank]
  nlinarith only [s]

/-- One table lookup for the satisfied tree edge, and one for a defect if the budget is positive. -/
def nextRow (col : Vector Bool k) (prev : Bank k B) (j : Fin (B+1)) (s : Bits k) : Meter ℕ :=
  let stay := prev[j.val].fetch s
  if j.val = 0 then ⟨stay.value, stay.work+2⟩ else
    let lower : Fin (B+1) := ⟨j.val-1, by omega⟩
    let flip := prev[lower.val].fetch (shift s col)
    ⟨stay.value+flip.value, stay.work+flip.work+4*(k+1)^2+6⟩

def tables (B : ℕ) : {n : ℕ} → Code k n → Meter (Bank k B)
  | _, .final target => buildBank (fun j => Table.tabulate k (fun s =>
    ⟨if hamming (shift s target)=j.val then 1 else 0, 4*(k+1)^2+2⟩))
  | _, .step col C =>
    let old := tables B C
    let new := buildBank (fun j => Table.tabulate k (nextRow col old.value j))
    ⟨new.value, old.work+new.work+1⟩

theorem tables_correct (C : Code k n) (B : ℕ) (j : Fin (B+1)) (s : Bits k) :
    (((tables B C).value[j.val]).fetch s).value = C.multiplicity s j.val := by
  induction C generalizing s j with
  | final target =>
    rw [tables, bank_get, Table.fetch_tabulate]
    simp [Code.multiplicity, Code.cost, Code.residual, hamming, shift, Fintype.sum_unique]
    rfl
  | step col C ih =>
    change (((buildBank _).value[j.val]).fetch s).value = _
    rw [bank_get, Table.fetch_tabulate, multiplicity_step]
    by_cases z : j.val = 0
    · simpa only [nextRow, z, if_true, add_zero] using ih j s
    · simp only [nextRow, z, if_false]
      rw [ih j s, ih ⟨j.val-1, by omega⟩ (shift s col)]

private def tableCount (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : ℕ) : ℕ :=
  (((tables b (compile T chords)).value[b]).fetch (fun _ => false)).value

/-- Impossible budgets return immediately, even if b has a large binary encoding. -/
def count (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : ℕ) : ℕ :=
  if b ≤ n+k then tableCount T chords b else 0

private theorem coded_energy (T : Tree n) (chords : Vector (Edge (n+1)) k) (x : Bits (n+1)) :
    (compile T chords).cost (fun _ => false) (treeErrors T x) = energy T chords x := by
  simp [Code.cost, energy, compile_correct]

private theorem tableCount_correct (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : ℕ) (root : Bool) :
    tableCount T chords b = Fintype.card {x : Bits (n+1) // x 0=root ∧ energy T chords x=b} := by
  have val := tables_correct (compile T chords) b (Fin.last b) (fun _ => false)
  change tableCount T chords b = _ at val
  rw [val, Code.multiplicity, Finset.sum_boole, ← Fintype.card_subtype]
  apply Fintype.card_congr
  let eq := pinnedEquiv T root
  refine (eq.subtypeEquiv (p := fun e => (compile T chords).cost (fun _ => false) e = b)
    (q := fun s => energy T chords s.val = b) ?_).trans ?_
  · intro e
    have h := coded_energy T chords (restore T root e)
    rw [errors_restore] at h
    change (compile T chords).cost (fun _ => false) e=b ↔ energy T chords (restore T root e)=b
    rw [h]
  · exact Equiv.subtypeSubtypeEquivSubtypeInter (fun x : Bits (n+1) => x 0=root)
      (fun x : Bits (n+1) => energy T chords x=b)

theorem energy_le (T : Tree n) (chords : Vector (Edge (n+1)) k) (x : Bits (n+1)) :
    energy T chords x ≤ n+k := by
  rw [raw_energy, ← raw_size T chords]
  exact List.length_filter_le _ _

theorem count_correct (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : ℕ) (root : Bool) :
    count T chords b = Fintype.card {x : Bits (n+1) // x 0=root ∧ energy T chords x=b} := by
  by_cases h : b ≤ n+k
  · simpa [count, h] using tableCount_correct T chords b root
  · haveI : IsEmpty {x : Bits (n+1) // x 0=root ∧ energy T chords x=b} :=
      ⟨fun x => h (x.property.2 ▸ energy_le T chords x.val)⟩
    simp [count, h]

theorem free_count (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : ℕ) :
    Fintype.card {x : Bits (n+1) // energy T chords x=b} = 2*count T chords b := by
  have byRoot (r : Bool) :
      (∑ e : Bits n, if energy T chords (restore T r e)=b then 1 else 0) = count T chords b := by
    rw [count_correct T chords b r, ← tableCount_correct T chords b r]
    have same (e : Bits n) : energy T chords (restore T r e) = (compile T chords).cost (fun _ => false) e := by
      simpa only [errors_restore] using (coded_energy T chords (restore T r e)).symm
    simp only [same]
    exact (tables_correct (compile T chords) b (Fin.last b) (fun _ => false)).symm
  rw [Fintype.card_subtype, Finset.card_filter,
    ← (freeEquiv T).symm.sum_comp (fun x => if energy T chords x=b then 1 else 0),
    Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ e : Bits n, if energy T chords (restore T true e)=b then 1 else 0) +
    (∑ e : Bits n, if energy T chords (restore T false e)=b then 1 else 0) = _
  rw [byRoot, byRoot, two_mul]

/-- All multiplicities fit within n+1 binary bits, including every partial table. -/
theorem entry_le (C : Code k n) (B : ℕ) (j : Fin (B+1)) (s : Bits k) :
    (((tables B C).value[j.val]).fetch s).value ≤ 2^n := by
  rw [tables_correct, Code.multiplicity, Finset.sum_boole]
  exact (Finset.card_le_univ _).trans_eq (by simp [Bits, Fintype.card_fun])

/-- Two array maps per tree contraction. Twelve elementary endpoint tests,
index copies, Boolean operations and writes per chord are charged. -/
def prepare : {n : ℕ} → Tree n → Vector (Edge (n+1)) k → Meter (Code k n)
  | _, .root, chords => ⟨.final (chords.map Edge.negative), 2*k+1⟩
  | _, .attach T p s, chords =>
    let recoded := prepare T (chords.map (contract p s))
    ⟨.step (chords.map touches) recoded.value, recoded.work+12*k+2⟩

theorem prepare_value (T : Tree n) (chords : Vector (Edge (n+1)) k) :
    (prepare T chords).value = compile T chords := by induction T <;> simp [prepare, compile, *]

theorem prepare_work (T : Tree n) (chords : Vector (Edge (n+1)) k) :
    (prepare T chords).work = 2*k+1+n*(12*k+2) := by
  induction T with
  | root => simp [prepare]
  | attach T p s ih => simp only [prepare, ih]; ring

/-- The conservative row charge includes key access through k nested binary branches. -/
def rowBound (k : ℕ) := 8*(k+1)^2+16
def layerBound (k B : ℕ) := (B+1)*((rowBound k+2)*2^k+3)+2

private theorem make_work {row : Fin (B+1) → Bits k → Meter ℕ} (h : ∀ j s, (row j s).work ≤ rowBound k) :
    (buildBank (fun j => Table.tabulate k (row j))).work+1 ≤ layerBound k B := by
  have ht (j : Fin (B+1)) : (Table.tabulate k (row j)).work ≤ (rowBound k+2)*2^k := by
    have := Table.tabulate_work k (rowBound k) (row j) (h j)
    omega
  have hb := bank_work (fun j => Table.tabulate k (row j)) ht
  unfold layerBound
  omega

private theorem next_work (col : Vector Bool k) (prev : Bank k B) (j : Fin (B+1)) (s : Bits k) :
    (nextRow col prev j s).work ≤ rowBound k := by
  unfold nextRow
  split <;> simp only [Table.fetch_work, rowBound] <;> nlinarith

theorem tables_work (C : Code k n) (B : ℕ) :
    (tables B C).work ≤ (n+1)*layerBound k B := by
  induction C with
  | final t =>
    simp only [Nat.zero_add, Nat.one_mul, tables]
    apply Nat.le_trans (Nat.le_succ _)
    apply make_work
    intro _ _
    dsimp [rowBound]
    omega
  | @step n col C ih =>
    change (tables B C).work + (buildBank (fun j => Table.tabulate k (nextRow col (tables B C).value j))).work + 1 ≤ _
    have step := make_work (next_work col (tables B C).value)
    rw [Nat.succ_mul]
    omega

def meteredCount (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : ℕ) : Meter ℕ :=
  if b ≤ n+k then
    let code := prepare T chords
    let mem := tables b code.value
    let row := mem.value[b].fetch (fun _ => false)
    ⟨row.value, code.work+mem.work+row.work+3⟩
  else ⟨0,1⟩

theorem metered_value (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : ℕ) :
    (meteredCount T chords b).value = count T chords b := by
  by_cases h : b ≤ n+k <;> simp [meteredCount, count, tableCount, h, prepare_value]

theorem count_work (T : Tree n) (chords : Vector (Edge (n+1)) k) (b : ℕ) :
    (meteredCount T chords b).work ≤
      2*k+1+n*(12*k+2) + (n+1)*layerBound k (min b (n+k)) + k+4 := by
  by_cases h : b ≤ n+k
  · simp only [meteredCount, if_pos h, prepare_work, Table.fetch_work, min_eq_left h]
    have := tables_work (prepare T chords).value b
    omega
  · simp only [meteredCount, if_neg h]
    omega

end PhysicalPnp.IsingSyndrome
