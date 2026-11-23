import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.FinRange

/-!
# The memory cost of existential queries

A retained state must suffice for all subsequent queries. The reader has no
other input-specific information. Preparation and query time are unconstrained.
-/

namespace PhysicalPnp.Capacity

abbrev Word (bits : Nat) := Fin bits → Bool

@[simp] theorem card_word (b : Nat) : Fintype.card (Word b) = 2 ^ b := by
  simp [Word, Fintype.card_fun]

/-- A separate query may be chosen after the input has been stored. -/
structure Summary {Input Query : Type} (answer : Input → Query → Bool) (State : Type) where
  store : Input → State
  read : State → Query → Bool
  correct : ∀ x, read (store x) = answer x

/-- If observations distinguish a family of inputs, so must their stored states. -/
theorem distinguishable_le_states {Input Query State Family : Type} [Fintype Family]
    [Fintype State] {answer : Input → Query → Bool} (summary : Summary answer State)
    (sample : Family → Input) (separates : Function.Injective (answer ∘ sample)) :
    Fintype.card Family ≤ Fintype.card State := by
  apply Fintype.card_le_of_injective (summary.store ∘ sample)
  intro a b sameState
  apply separates
  exact (summary.correct (sample a)).symm.trans
    ((congrArg summary.read sameState).trans (summary.correct (sample b)))

/-- The available memory is a fixed-width binary string. -/
def Fits {Input Query : Type} (answer : Input → Query → Bool) (bits : Nat) : Prop :=
  Nonempty (Summary answer (Word bits))

private def resize {a : Nat} (b : Nat) (x : Word a) : Word b :=
  fun i => if h : i.val < a then x ⟨i.val, h⟩ else false

private theorem resize_restore {a b : Nat} (h : a ≤ b) (x : Word a) :
    resize a (resize b x) = x := by
  funext i
  simp [resize, i.isLt, Nat.lt_of_lt_of_le i.isLt h]

theorem fits_mono {Input Query : Type} {answer : Input → Query → Bool} {a b : Nat}
    (h : a ≤ b) (small : Fits answer a) : Fits answer b := by
  obtain ⟨s⟩ := small
  exact ⟨{
    store := fun x => resize b (s.store x)
    read := fun y => s.read (resize a y)
    correct := fun x => by rw [resize_restore h, s.correct]
  }⟩

/-- With unrestricted query time, the original input always suffices. -/
theorem fits_description {Query : Type} {m : Nat} (answer : Word m → Query → Bool) :
    Fits answer m :=
  ⟨⟨id, answer, fun _ => rfl⟩⟩

/-- Storing an arbitrary witness so each of its bits can be recovered. -/
theorem witness_fits_iff (n b : Nat) : Fits (id : Word n → Word n) b ↔ n ≤ b := by
  constructor
  · rintro ⟨s⟩
    have h := distinguishable_le_states s (id : Word n → Word n) Function.injective_id
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa using h)
  · intro h
    exact fits_mono h (fits_description id)

/-- An assignment is indexed by its unsigned binary value. -/
abbrev Assignment (width : Nat) := Fin (2 ^ width)

/-- The first group of variables is fixed by a query; the second can vary freely. -/
abbrev Relation (visible hidden : Nat) := Assignment visible → Assignment hidden → Bool

def project {k d : Nat} (R : Relation k d) (q : Assignment k) : Bool :=
  decide (∃ w, R q w = true)

theorem project_true_iff {k d : Nat} (R : Relation k d) (q : Assignment k) :
    project R q = true ↔ ∃ w, R q w = true := by
  simp [project]

/-- Every Boolean profile occurs, even with an arbitrarily large hidden suffix. -/
@[simp] theorem project_constant_suffix {k d : Nat} (row : Word (2 ^ k)) :
    project (d := d) (fun q _ => row q) = row := by
  funext q
  apply Bool.eq_iff_iff.mpr
  rw [project_true_iff]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨⟨0, Nat.two_pow_pos d⟩, h⟩⟩

/-- Any exact reader of prefix extendibility must have this many distinct states. -/
theorem projected_states {k d : Nat} {State : Type} [Fintype State]
    (s : Summary (@project k d) State) : 2 ^ (2 ^ k) ≤ Fintype.card State := by
  let sample (row : Word (2 ^ k)) : Relation k d := fun q _ => row q
  have separates : Function.Injective (project ∘ sample) := by
    intro a b h
    simpa [Function.comp_def, sample] using h
  simpa using distinguishable_le_states s sample separates

/-- Entropy in nats needed by an equiprobable set of distinguishable profiles.
The upper bound on the log-cardinality of the admissible memory is a hypothesis. -/
theorem projected_entropy_le {k d : Nat} {State : Type} [Fintype State]
    (s : Summary (@project k d) State) {cap : ℝ}
    (entropyCap : Real.log (Fintype.card State) ≤ cap) :
    2 ^ k * Real.log 2 ≤ cap := by
  have h : (2 : ℝ) ^ (2 ^ k : Nat) ≤ Fintype.card State := by
    exact_mod_cast projected_states s
  have logBound := Real.log_le_log (pow_pos (by norm_num : (0 : ℝ) < 2) _) h
  rw [Real.log_pow] at logBound
  exact le_trans (by exact_mod_cast logBound) entropyCap

/-- Conditional use of a horizon entropy budget. Area and Planck area share units. -/
theorem projected_area_lower_bound {k d : Nat} {State : Type} [Fintype State]
    (s : Summary (@project k d) State) {area planckArea : ℝ} (positive : 0 < planckArea)
    (horizonCap : Real.log (Fintype.card State) ≤ area / (4 * planckArea)) :
    (2 ^ k * Real.log 2) * (4 * planckArea) ≤ area :=
  (le_div_iff₀ (mul_pos (by norm_num) positive)).mp (projected_entropy_le s horizonCap)

/-- The projected truth table attains the lower bound by direct lookup. -/
theorem projected_fits_iff (k d b : Nat) : Fits (@project k d) b ↔ 2 ^ k ≤ b := by
  constructor
  · rintro ⟨s⟩
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa using projected_states s)
  · intro h
    apply fits_mono h
    exact ⟨⟨project, id, fun _ => rfl⟩⟩

/-- With no variables pinned, the only query asks for existence. -/
theorem decision_fits_iff (d b : Nat) : Fits (@project 0 d) b ↔ 1 ≤ b := by
  simpa using projected_fits_iff 0 d b

/-- For m-bit descriptions, retain the cheaper of the description and its answers. -/
theorem description_projection_fits {m k d : Nat} (interpret : Word m → Relation k d) :
    Fits (project ∘ interpret) (min m (2 ^ k)) := by
  rcases Nat.le_total m (2 ^ k) with h | h
  · rw [Nat.min_eq_left h]
    exact fits_description _
  · rw [Nat.min_eq_right h]
    exact ⟨⟨project ∘ interpret, id, fun _ => rfl⟩⟩

/-- The input explicitly supplies the first observable answers. Extra positions are zero. -/
def indexedRelation (m k d : Nat) (x : Word m) : Relation k d :=
  fun q _ => resize (2 ^ k) x q

private theorem project_indexed (m k d : Nat) (x : Word m) :
    project (indexedRelation m k d x) = resize (2 ^ k) x :=
  project_constant_suffix (resize (2 ^ k) x)

/-- This concrete description family attains the smaller of both upper bounds. -/
theorem indexed_projection_fits_iff (m k d b : Nat) :
    Fits (project ∘ indexedRelation m k d) b ↔ min m (2 ^ k) ≤ b := by
  constructor
  · rintro ⟨s⟩
    let r := min m (2 ^ k)
    have hm : r ≤ m := Nat.min_le_left _ _
    have hq : r ≤ 2 ^ k := Nat.min_le_right _ _
    let sample (x : Word r) : Word m := resize m x
    have separates : Function.Injective ((project ∘ indexedRelation m k d) ∘ sample) := by
      intro x y e
      funext i
      let q : Assignment k := ⟨i.val, Nat.lt_of_lt_of_le i.isLt hq⟩
      have lookup := congrFun e q
      simpa [Function.comp_def, project_indexed, sample, q, resize, i.isLt,
        Nat.lt_of_lt_of_le i.isLt hm] using lookup
    have bound := distinguishable_le_states s sample separates
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [r] using bound)
  · intro h
    exact fits_mono h (description_projection_fits _)

/-- A streaming alternative when only one prefix is requested. The remaining
count also serves as the next index, and `seen` accumulates a single bit. -/
def scan (test : Nat → Bool) : Nat → Bool → Bool
  | 0, seen => seen
  | n + 1, seen => scan test n (seen || test n)

theorem scan_true_iff (test : Nat → Bool) (n : Nat) (seen : Bool) :
    scan test n seen = true ↔ seen = true ∨ ∃ i, i < n ∧ test i = true := by
  induction n generalizing seen with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, ih, Bool.or_eq_true_iff]
    constructor
    · rintro ((h | h) | ⟨i, hi, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨n, Nat.lt_succ_self n, h⟩
      · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h⟩
    · rintro (h | ⟨i, hi, h⟩)
      · exact Or.inl (Or.inl h)
      · obtain small | rfl := Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)
        · exact Or.inr ⟨i, small, h⟩
        · exact Or.inl (Or.inr h)

theorem scan_project {k d : Nat} (R : Relation k d) (q : Assignment k) :
    scan (fun i => if h : i < 2 ^ d then R q ⟨i, h⟩ else false) (2 ^ d) false = project R q := by
  apply Bool.eq_iff_iff.mpr
  rw [scan_true_iff, project_true_iff]
  simp only [Bool.false_eq_true, false_or]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, by simpa [hi] using h⟩
  · rintro ⟨i, h⟩
    exact ⟨i.val, i.isLt, by simpa [i.isLt] using h⟩

/-! ## Charging reads of the prepared memory

The input subset lists the variables allowed to be true. A query lists variables
that must be true. Their containment characterizes satisfiability of these unit
clauses. The complete data structure may be precomputed without a time limit.
-/

abbrev VarSet (m : Nat) := Finset (Fin m)

def extendible {m : Nat} (allowed required : VarSet m) : Bool :=
  decide (required ⊆ allowed)

theorem extendible_iff_assignment {m : Nat} (allowed required : VarSet m) :
    extendible allowed required = true ↔
      ∃ assignment : VarSet m, required ⊆ assignment ∧ assignment ⊆ allowed := by
  simp only [extendible, decide_eq_true_eq]
  exact ⟨fun h => ⟨required, Finset.Subset.rfl, h⟩, fun ⟨_, h, h'⟩ => h.trans h'⟩

/-- An adaptive reader of depth t. A branch may choose its next address from the bit just read. -/
inductive Reader (Cell : Type) : Nat → Type where
  | done (answer : Bool) : Reader Cell 0
  | probe {t : Nat} (address : Cell) (next : Bool → Reader Cell t) : Reader Cell (t + 1)

def Reader.eval {Cell : Type} (memory : Cell → Bool) : {t : Nat} → Reader Cell t → Bool
  | _, .done answer => answer
  | _, .probe address next => (next (memory address)).eval memory

/-- A fixed-length record of each chosen address and reply in execution order. -/
def Transcript (Cell : Type) : Nat → Type
  | 0 => Unit
  | t + 1 => (Cell × Bool) × Transcript Cell t

def Reader.trace {Cell : Type} (memory : Cell → Bool) : {t : Nat} →
    Reader Cell t → Transcript Cell t
  | _, .done _ => ()
  | _, .probe address next =>
    ((address, memory address), (next (memory address)).trace memory)

private def transcriptFintype (Cell : Type) [Fintype Cell] :
    (t : Nat) → Fintype (Transcript Cell t)
  | 0 => inferInstanceAs (Fintype Unit)
  | t + 1 => @instFintypeProd _ _ inferInstance (transcriptFintype Cell t)

private instance {Cell : Type} [Fintype Cell] {t : Nat} : Fintype (Transcript Cell t) :=
  transcriptFintype Cell t

private theorem transcript_card {Cell : Type} [Fintype Cell] (t : Nat) :
    Fintype.card (Transcript Cell t) = (2 * Fintype.card Cell) ^ t := by
  induction t with
  | zero => simp [Transcript]
  | succ t ih =>
    change Fintype.card ((Cell × Bool) × Transcript Cell t) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, ih, pow_succ]
    ac_rfl

/-- Memory images with equal transcripts can be exchanged along the first reader's path. -/
theorem Reader.eval_exchange {Cell : Type} {t : Nat} (first second : Reader Cell t)
    (x y : Cell → Bool) (h : first.trace x = second.trace y) :
    first.eval y = first.eval x := by
  induction first with
  | done => rfl
  | probe address next ih =>
    cases second with
    | probe address' next' =>
      have pair := Prod.mk.inj h
      obtain ⟨rfl, sameBit⟩ := Prod.mk.inj pair.1
      have recurse := ih (x address) (next' (y address)) pair.2
      simpa only [eval, ← sameBit] using recurse

/-- An exact reader for every unit-clause query needs enough possible transcripts to
distinguish every input, even if preprocessing computes arbitrary Boolean functions. -/
theorem adaptive_cell_bound {m t : Nat} {Cell : Type} [Fintype Cell]
    (store : VarSet m → Cell → Bool) (reader : VarSet m → Reader Cell t)
    (correct : ∀ x q, (reader q).eval (store x) = extendible x q) :
    2 ^ m ≤ (2 * Fintype.card Cell) ^ t := by
  let diagonal (x : VarSet m) := (reader x).trace (store x)
  have separates : Function.Injective diagonal := by
    intro x y same
    have hx := Reader.eval_exchange (reader x) (reader y) (store x) (store y) same
    have hy := Reader.eval_exchange (reader y) (reader x) (store y) (store x) same.symm
    simp only [correct, extendible, Finset.Subset.rfl, decide_true, decide_eq_true_eq] at hx hy
    exact Finset.Subset.antisymm hx hy
  have h := Fintype.card_le_of_injective diagonal separates
  simpa [VarSet, Fintype.card_finset, transcript_card] using h

private def testCells {Cell : Type} (required : Cell → Bool) (ok : Bool) :
    (xs : List Cell) → Reader Cell xs.length
  | [] => .done ok
  | i :: xs => .probe i fun b => testCells required (ok && (!required i || b)) xs

private theorem testCells_correct {Cell : Type} (required memory : Cell → Bool)
    (ok : Bool) (xs : List Cell) :
    (testCells required ok xs).eval memory = true ↔
      ok = true ∧ ∀ i ∈ xs, required i = true → memory i = true := by
  induction xs generalizing ok with
  | nil => simp [testCells, Reader.eval]
  | cons i xs ih =>
    simp only [testCells, Reader.eval, ih, List.forall_mem_cons]
    cases hi : required i <;> cases hb : memory i <;> simp [hi, hb, and_assoc]

/-- A uniform scan of the raw m-bit description with exactly m reads. -/
theorem linear_cell_reader (m : Nat) :
    ∃ reader : VarSet m → Reader (Fin m) m, ∀ x q,
      (reader q).eval (fun i => decide (i ∈ x)) = extendible x q := by
  let scanRequired (q : VarSet m) := testCells (fun i => decide (i ∈ q)) true (List.finRange m)
  let widthEq := congrArg (Reader (Fin m)) (List.length_finRange (n := m))
  refine ⟨fun q => cast widthEq (scanRequired q), ?_⟩
  intro x q
  have eval_cast {a b : Nat} (h : a = b) (r : Reader (Fin m) a) (memory : Fin m → Bool) :
      (cast (congrArg (Reader (Fin m)) h) r).eval memory = r.eval memory := by cases h; rfl
  rw [eval_cast (List.length_finRange (n := m)) (scanRequired q)]
  apply Bool.eq_iff_iff.mpr
  simp [scanRequired, testCells_correct, List.mem_finRange, extendible, Finset.subset_iff]

abbrev NonemptyQuery (m : Nat) := {q : VarSet m // q ≠ ∅}

theorem card_nonempty_query (m : Nat) : Fintype.card (NonemptyQuery m) = 2 ^ m - 1 := by
  change Fintype.card {q : VarSet m // ¬ (fun s : VarSet m => s = ∅) q} = _
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp [VarSet, Fintype.card_finset]

/-- Address depends on the query, and final postprocessing can use both the query and the bit. -/
structure OneProbe (m : Nat) (Cell : Type) where
  store : VarSet m → Cell → Bool
  address : NonemptyQuery m → Cell
  decode : NonemptyQuery m → Bool → Bool
  correct : ∀ x q, decode q (store x (address q)) = extendible x q.val

private theorem same_decoder {f g : Bool → Bool} {off on : Bool}
    (hf0 : f off = false) (hf1 : f on = true)
    (hg0 : g off = false) (hg1 : g on = true) : f = g := by
  funext b
  cases off <;> cases on <;> cases b <;> simp_all

/-- Each nonempty required subset needs a different cell even with arbitrary unary decoders. -/
theorem one_probe_cell_bound {m : Nat} {Cell : Type} [Fintype Cell] (s : OneProbe m Cell) :
    2 ^ m - 1 ≤ Fintype.card Cell := by
  have off (q : NonemptyQuery m) : s.decode q (s.store ∅ (s.address q)) = false := by
    simpa [extendible, q.property] using s.correct ∅ q
  have on (q : NonemptyQuery m) : s.decode q (s.store Finset.univ (s.address q)) = true := by
    simpa [extendible] using s.correct Finset.univ q
  have separate : Function.Injective s.address := by
    intro q r shared
    have decoders : s.decode q = s.decode r :=
      same_decoder (off q) (on q) (shared ▸ off r) (shared ▸ on r)
    have answers (x : VarSet m) : extendible x q.val = extendible x r.val := by
      rw [← s.correct x q, ← s.correct x r, decoders, shared]
    apply Subtype.ext
    apply Finset.Subset.antisymm
    · simpa [extendible] using answers r.val
    · simpa [extendible] using (answers q.val).symm
  simpa [card_nonempty_query] using Fintype.card_le_of_injective s.address separate

/-- Exact upper bound, with one precomputed bit for each nonempty required subset. -/
def oneProbeTable (m : Nat) : OneProbe m (NonemptyQuery m) where
  store := fun x q => extendible x q.val
  address := id
  decode := fun _ b => b
  correct := fun _ _ => rfl

end PhysicalPnp.Capacity
