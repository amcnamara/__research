import PhysicalPnp.Simulation

/-! A finite, locally checkable history of a verifier and its output relay. -/

namespace PhysicalPnp.Verification

/-- Cells in the observer's past cone with t updates still to go. -/
abbrev Window (S : Type) (t : ℕ) := {row : List S // row.length = 2 * t + 1}

private theorem length_segment {S : Type} (row : ℤ → S) (i : ℤ) (n : ℕ) :
    (segment row i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [segment, ih]

private theorem length_sweep {S : Type} (rule : Rule S) :
    ∀ l : List S, (sweep rule l).1.length = l.length - 2
  | [] | [_] | [_, _] => rfl
  | a :: b :: c :: xs => by
    change (rule a b c :: (sweep rule (b :: c :: xs)).1).length = _
    have h := length_sweep rule (b :: c :: xs)
    simp only [List.length_cons] at h ⊢
    omega

def initialWindow {S : Type} (row : ℤ → S) (i : ℤ) (t : ℕ) : Window S t :=
  ⟨segment row (i - t) (2 * t + 1), length_segment ..⟩

def nextWindow {S : Type} (rule : Rule S) {t : ℕ} (row : Window S (t + 1)) : Window S t :=
  ⟨(sweep rule row.val).1, by rw [length_sweep, row.property]; omega⟩

/-- All row widths are fixed in advance, including the singleton observation row. -/
inductive History (S : Type) : ℕ → Type where
  | finish (row : Window S 0) : History S 0
  | earlier {t : ℕ} (row : Window S (t + 1)) (rest : History S t) : History S (t + 1)

def History.finalRow {S : Type} : {t : ℕ} → History S t → Window S 0
  | _, .finish row => row
  | _, .earlier _ rest => rest.finalRow

def History.entries {S : Type} : {t : ℕ} → History S t → ℕ
  | _, .finish row => row.val.length
  | _, .earlier row rest => row.val.length + rest.entries

theorem entries_exact {S : Type} {t : ℕ} (h : History S t) : h.entries = (t + 1) ^ 2 := by
  induction h with
  | finish row => simp [History.entries, row.property]
  | earlier row rest ih => simp only [History.entries, row.property, ih]; ring

theorem entries_at_deadline {S : Type} (p : Polynomial ℕ) (n : ℕ) (h : History S (p.eval n)) :
    h.entries = ((p + 1) ^ 2).eval n := by simp [entries_exact, Polynomial.eval_pow]

theorem pin_and_transition_count {S : Type} {t : ℕ} (h : History S t) :
    h.entries = (2 * t + 1) + t ^ 2 := by rw [entries_exact]; ring

/-- Compare the supplied top row with the loader, then each supplied row with
the sweep of the preceding *supplied* row. Each transition uses three neighbors. -/
def check {S : Type} [DecidableEq S] (rule : Rule S) :
    {t : ℕ} → Window S t → History S t → Bool
  | _, expected, .finish row => decide (row = expected)
  | _, expected, .earlier row rest => decide (row = expected) && check rule (nextWindow rule row) rest

def build {S : Type} (rule : Rule S) : {t : ℕ} → Window S t → History S t
  | 0, row => .finish row
  | _ + 1, row => .earlier row (build rule (nextWindow rule row))

/-- Exactly one history passes at each pinned initial row. -/
theorem check_iff_build {S : Type} [DecidableEq S] (rule : Rule S) {t : ℕ}
    (expected : Window S t) (h : History S t) : check rule expected h = true ↔ h = build rule expected := by
  induction h with
  | finish row => simp [check, build]
  | earlier row rest ih =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, ih, build, History.earlier.injEq]
    constructor
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨rfl, h⟩

theorem build_final_contract {S : Type} (rule : Rule S) {t : ℕ} (start : Window S t) :
    (build rule start).finalRow.val = (contract rule t start.val).1 := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih (nextWindow rule start)

/-- A checked singleton output agrees with the infinite-line observation, in both directions. -/
theorem checked_observation_iff {S : Type} [DecidableEq S] (rule : Rule S)
    (start : ℤ → S) (read : S → Bool) (t : ℕ) (i : ℤ) (b : Bool) :
    (∃ h : History S t, check rule (initialWindow start i t) h = true ∧
      ∃ z, h.finalRow.val = [z] ∧ read z = b) ↔ read (evolve rule start t i) = b := by
  let row := initialWindow start i t
  have finalEq : (build rule row).finalRow.val = [evolve rule start t i] := by
    rw [build_final_contract]
    exact congrArg Prod.fst (contract_cone rule start t i)
  constructor
  · rintro ⟨hist, valid, z, out, hb⟩
    have unique : hist = build rule row := (check_iff_build ..).mp valid
    rw [unique, finalEq] at out
    rw [(List.cons.inj out).1]
    exact hb
  · intro hb
    exact ⟨build rule row, (check_iff_build ..).mpr rfl, _, finalEq, hb⟩

private def mismatches {S : Type} [DecidableEq S] : List S → List S → ℕ
  | [], ys => ys.length
  | _ :: xs, [] => xs.length + 1
  | x :: xs, y :: ys => (if x = y then 0 else 1) + mismatches xs ys

private theorem mismatches_zero {S : Type} [DecidableEq S] (xs ys : List S) :
    mismatches xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil => simp [mismatches]
  | cons x xs ih =>
    cases ys with
    | nil => simp [mismatches]
    | cons y ys => by_cases h : x = y <;> simp [mismatches, h, ih]

private theorem mismatches_le_length {S : Type} [DecidableEq S] (xs ys : List S)
    (width : xs.length = ys.length) : mismatches xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp_all [mismatches]
  | cons x xs ih =>
    cases ys with
    | nil => simp at width
    | cons y ys =>
      have tail := ih ys (by simpa using width)
      by_cases h : x = y <;> simp [mismatches, h] <;> omega

/-- Count each initial pin or four-cell transition that disagrees with the stored history. -/
def defects {S : Type} [DecidableEq S] (rule : Rule S) :
    {t : ℕ} → Window S t → History S t → ℕ
  | _, expected, .finish row => mismatches row.val expected.val
  | _, expected, .earlier row rest => mismatches row.val expected.val + defects rule (nextWindow rule row) rest

theorem defects_zero_iff {S : Type} [DecidableEq S] (rule : Rule S)
    {t : ℕ} (expected : Window S t) (h : History S t) :
    defects rule expected h = 0 ↔ check rule expected h = true := by
  induction h with
  | finish row => simp [defects, check, mismatches_zero, Subtype.ext_iff]
  | earlier row rest ih => simp [defects, check, mismatches_zero, Subtype.ext_iff, ih]

theorem defects_le_entries {S : Type} [DecidableEq S] (rule : Rule S)
    {t : ℕ} (expected : Window S t) (h : History S t) : defects rule expected h ≤ h.entries := by
  induction h with
  | finish row => exact mismatches_le_length _ _ (row.property.trans expected.property.symm)
  | earlier row rest ih =>
    exact Nat.add_le_add (mismatches_le_length _ _ (row.property.trans expected.property.symm))
      (ih (nextWindow rule row))

private theorem map_singleton_iff {S : Type} (read : S → Bool) (row : List S) (b : Bool) :
    row.map read = [b] ↔ ∃ z, row = [z] ∧ read z = b := by
  cases row with
  | nil => simp
  | cons x xs => cases xs <;> simp

/-- A classical integer-valued energy with one additional output pin. -/
def energy {S : Type} [DecidableEq S] (rule : Rule S) {t : ℕ}
    (expected : Window S t) (read : S → Bool) (b : Bool) (h : History S t) : ℕ :=
  defects rule expected h + if h.finalRow.val.map read = [b] then 0 else 1

theorem energy_le_term_count {S : Type} [DecidableEq S] (rule : Rule S) {t : ℕ}
    (row : Window S t) (read : S → Bool) (b : Bool) (h : History S t) :
    energy rule row read b h ≤ (t + 1) ^ 2 + 1 := by
  have bound := defects_le_entries rule row h
  rw [entries_exact] at bound
  unfold energy
  split <;> omega

theorem energy_zero_iff {S : Type} [DecidableEq S] (rule : Rule S) {t : ℕ}
    (expected : Window S t) (read : S → Bool) (b : Bool) (h : History S t) :
    energy rule expected read b h = 0 ↔
      check rule expected h = true ∧ ∃ z, h.finalRow.val = [z] ∧ read z = b := by
  rw [← map_singleton_iff]
  by_cases out : h.finalRow.val.map read = [b] <;> simp [energy, out, defects_zero_iff]

/-- Each site loads the mark at its own coordinate. The certificate follows the delimiter. -/
def loadPair (D : LocalDevice) (x w : Word) : ℤ → D.State :=
  fun i => D.load (decide (i = 0)) (layout x w i)

theorem machine_load_pair (M : Machine) (x w : Word) :
    loadPair M.device x w = fun i => (M.encode (M.initial x w) i, false) := by
  funext i
  simp [loadPair, Machine.device, Machine.initial, Machine.encode, eq_comm]

/-- The observer checks one record for one supplied certificate. -/
def Observed (M : Machine) (x w : Word) (t : ℕ) (b : Bool) : Prop :=
  ∃ h : History M.Site t, check M.signalRule (initialWindow (loadPair M.device x w) 0 t) h = true ∧
    ∃ z, h.finalRow.val = [z] ∧ M.device.read z = b

theorem observed_halt_iff (M : Machine) (x w : Word) (t : ℕ) (b a : Bool)
    (halts : (M.run (M.initial x w) t).control = .halt b) :
    Observed M x w (t + t + 1) a ↔ b = a := by
  unfold Observed
  rw [checked_observation_iff, machine_load_pair]
  change (M.network (M.initial x w) (t + t + 1) 0).2 = a ↔ _
  rw [M.origin_output x w t b halts]

/-- One homogeneous verifier device and two polynomial bounds work for every input.
An accepting cone exists exactly when some bounded certificate makes the verifier accept. -/
theorem np_has_local_histories {L : Language} (mem : InNP L) :
    ∃ (V : Machine) (s clock : Polynomial ℕ), ∀ x : Word,
      L x = true ↔ ∃ w : Word, w.length ≤ s.eval x.length ∧
        Observed V x w (clock.eval x.length) true := by
  obtain ⟨V, s, p, total, spec⟩ := mem
  refine ⟨V, s, p + p + 1, fun x => ?_⟩
  simp only [spec x, Polynomial.eval_add, Polynomial.eval_one]
  constructor
  · rintro ⟨w, length, accepts⟩
    exact ⟨w, length, (observed_halt_iff V x w _ true true accepts).mpr rfl⟩
  · rintro ⟨w, length, observed⟩
    obtain ⟨b, halt⟩ := total x w length
    have yes := (observed_halt_iff V x w _ b true halt).mp observed
    exact ⟨w, length, yes ▸ halt⟩

theorem np_zero_energy {L : Language} (mem : InNP L) :
    ∃ (V : Machine) (s clock : Polynomial ℕ), ∀ x : Word,
      L x = true ↔ ∃ w : Word, w.length ≤ s.eval x.length ∧
        ∃ h : History V.Site (clock.eval x.length),
          energy V.signalRule (initialWindow (loadPair V.device x w) 0 (clock.eval x.length))
            V.device.read true h = 0 := by
  obtain ⟨V, s, clock, spec⟩ := np_has_local_histories mem
  exact ⟨V, s, clock, fun x => by simpa only [Observed, energy_zero_iff] using spec x⟩

end PhysicalPnp.Verification
