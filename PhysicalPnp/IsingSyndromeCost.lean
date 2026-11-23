import PhysicalPnp.IsingSyndrome
import Mathlib.Logic.Equiv.Fin.Basic

/-! Strictly materialized dynamic programming on the k fundamental cycle parities
and the requested Hamming weight. The meter counts operations on indexed records,
Boolean keys, table nodes and binary count words. Individual Turing-tape moves are unmetered.
This use of parity states is related to [Wolf's syndrome trellis](https://doi.org/10.1109/TIT.1978.1055821). -/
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

/-- Logarithmically many independent cycles give polynomial logical work in the edge list. -/
theorem logarithmic_rank_work (T : Tree n) (chords : Vector (Edge (n+1)) k) (b d : ℕ)
    (rank : k ≤ ((n+k+1)^d).log2) :
    (meteredCount T chords b).work ≤ 2*k+1+n*(12*k+2) +
      (n+1)*((n+k+1)*((rowBound k+2)*(n+k+1)^d+3)+2)+k+4 := by
  apply (count_work T chords b).trans
  have power := (Nat.le_log2 (by positivity : (n+k+1)^d ≠ 0)).mp rank
  unfold layerBound
  gcongr
  exact min_le_right _ _

/-- One dynamic program returns the entire weight enumerator. Row collection
charges one length-k lookup and three vector operations per coefficient. -/
def spectrum (T : Tree n) (chords : Vector (Edge (n+1)) k) : Meter (Vector ℕ (n+k+1)) :=
  let code := prepare T chords
  let tab := tables (n+k) code.value
  ⟨Vector.ofFn (fun j => (tab.value[j.val].fetch (fun _ => false)).value),
   code.work+tab.work+(n+k+1)*(k+4)+2⟩

theorem spectrum_get (T : Tree n) (chords : Vector (Edge (n+1)) k) (j : Fin (n+k+1)) (r : Bool) :
    (spectrum T chords).value[j.val] = Fintype.card {x : Bits (n+1) // x 0=r ∧ energy T chords x=j.val} := by
  rw [← tableCount_correct]
  simp only [spectrum, Vector.getElem_ofFn, prepare_value]
  exact (tables_correct (compile T chords) (n+k) j _).trans
    (tables_correct (compile T chords) j.val (Fin.last j.val) _).symm

theorem spectrum_work (T : Tree n) (chords : Vector (Edge (n+1)) k) :
    (spectrum T chords).work ≤ 2*k+1+n*(12*k+2)+(n+1)*layerBound k (n+k)+(n+k+1)*(k+4)+2 := by
  simp only [spectrum, prepare_work]
  have := tables_work (prepare T chords).value (n+k)
  omega

def minimum (T : Tree n) (chords : Vector (Edge (n+1)) k) : ℕ :=
  (spectrum T chords).value.toList.findIdx (fun x => decide (0<x))

private theorem spectrum_pos (T : Tree n) (chords : Vector (Edge (n+1)) k) (j : Fin (n+k+1)) (r : Bool) :
    0 < (spectrum T chords).value[j.val] ↔ ∃ x : Bits (n+1), x 0=r ∧ energy T chords x=j.val := by
  rw [spectrum_get _ _ _ r, Fintype.card_pos_iff]
  exact ⟨fun ⟨x⟩ => ⟨x.val,x.property⟩, fun ⟨x,h⟩ => ⟨⟨x,h⟩⟩⟩

theorem minimum_le (T : Tree n) (chords : Vector (Edge (n+1)) k) (x : Bits (n+1)) :
    minimum T chords ≤ energy T chords x := by
  by_contra! h
  let j : Fin (n+k+1) := ⟨energy T chords x, Nat.lt_succ_of_le (energy_le T chords x)⟩
  have yes := (spectrum_pos T chords j (x 0)).2 ⟨x,rfl,rfl⟩
  have no := List.not_of_lt_findIdx (p := fun y : ℕ => decide (0<y))
    (xs := (spectrum T chords).value.toList) h
  simp only [Vector.getElem_toList, decide_eq_false_iff_not] at no
  exact no yes

theorem minimum_attained (T : Tree n) (chords : Vector (Edge (n+1)) k) (r : Bool) :
    ∃ x : Bits (n+1), x 0=r ∧ energy T chords x=minimum T chords := by
  have bound := (minimum_le T chords (fun _ => r)).trans (energy_le T chords _)
  let j : Fin (n+k+1) := ⟨minimum T chords, Nat.lt_succ_of_le bound⟩
  apply (spectrum_pos T chords j r).1
  have inside : minimum T chords < (spectrum T chords).value.toList.length := by
    simpa only [Vector.length_toList] using (Nat.lt_succ_of_le bound)
  have hit := List.findIdx_getElem (p := fun y : ℕ => decide (0<y)) (w := inside)
  simpa only [Vector.getElem_toList, decide_eq_true_eq] using hit

/-- Every inconsistent parallel pair incurs exactly one defect for every spin state. -/
def Edge.opposite (e : Edge v) : Edge v := {e with negative := !e.negative}

theorem opposite_bad (e : Edge v) (x : Bits v) : e.opposite.bad x = !(e.bad x) := by
  cases a : x e.left <;> cases b : x e.right <;> cases s : e.negative <;> simp [Edge.opposite, Edge.bad, a,b,s]

theorem complementary_pairs (es : List (Edge v)) (x : Bits v) :
    ((es ++ es.map Edge.opposite).filter (fun e => e.bad x)).length = es.length := by
  rw [List.filter_append, List.length_append, List.filter_map, List.length_map]
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : e.bad x <;> simp [Function.comp_def, opposite_bad, h] at ih ⊢ <;> omega

/-- With any number or geometry of contradictory chord pairs, the entire chord
sector has constant energy. The remaining tree always admits a defect-free state. -/
theorem paired_energy (T : Tree n) (chords : Vector (Edge (n+1)) k) (x : Bits (n+1)) :
    energy T (chords ++ chords.map Edge.opposite) x = hamming (treeErrors T x)+k := by
  rw [raw_energy, rawEdges, List.filter_append, List.length_append, Vector.toList_append, Vector.toList_map,
    complementary_pairs]
  have eq := congrArg (fun l : List Bool => (l.filter id).length) (tree_edge_list T x)
  simpa [hamming, List.filter_map, Function.comp_def] using congrArg (fun a => a+k) eq

theorem paired_minimum (T : Tree n) (chords : Vector (Edge (n+1)) k) :
    minimum T (chords ++ chords.map Edge.opposite) = k := by
  obtain ⟨x, _, att⟩ := minimum_attained T (chords ++ chords.map Edge.opposite) false
  rw [paired_energy] at att
  have lower := minimum_le T (chords ++ chords.map Edge.opposite) (restore T false (fun _ => false))
  rw [paired_energy, errors_restore] at lower
  have zero : hamming (fun _ : Fin n => false) = 0 := by simp [hamming, List.ofFn_const]
  rw [zero, Nat.zero_add] at lower
  omega

def complete (v : ℕ) : Vector (Edge v) (v*v) := Vector.ofFn (fun j =>
  let pair := finProdFinEquiv.symm j
  ⟨pair.1,pair.2,false⟩)

theorem complete_pair (a b : Fin v) : ∃ j : Fin (v*v), (complete v)[j.val] = ⟨a,b,false⟩ := by
  refine ⟨finProdFinEquiv (a,b), ?_⟩
  simp only [complete, Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

/-- A complete underlying interaction graph with two signed chords per ordered pair. -/
theorem dense_control (T : Tree n) :
    minimum T (complete (n+1) ++ (complete (n+1)).map Edge.opposite) = (n+1)*(n+1) := paired_minimum T _

end PhysicalPnp.IsingSyndrome
