import PhysicalPnp.Metropolis

/-! Executable exact model counting on a supplied linear schedule of live variables. -/

namespace PhysicalPnp.Frontier

open Std.Sat
open scoped BigOperators

abbrev Values (w : ℕ) := Fin w → Bool

/-- Value and logical operations performed. A table lookup visits one node
per live bit plus its leaf. Clause scans charge one literal test per inspected literal. -/
structure Meter (α : Type) where
  value : α
  work : ℕ

inductive Table : ℕ → Type where
  | leaf (multiplicity : ℕ) : Table 0
  | fork {w : ℕ} (low high : Table w) : Table (w + 1)

namespace Table

def fetch {w : ℕ} : Table w → Values w → Meter ℕ
  | .leaf k, _ => ⟨k, 1⟩
  | .fork low high, x =>
    let r := if x 0 then high.fetch (Fin.tail x) else low.fetch (Fin.tail x)
    ⟨r.value, r.work + 1⟩

theorem fetch_work {w : ℕ} (table : Table w) (x : Values w) : (table.fetch x).work = w + 1 := by
  induction table with
  | leaf => rfl
  | fork low high hl hh => cases h : x 0 <;> simp [fetch, h, hl, hh]

/-- Strict materialization of every row, including a charge for each allocated node. -/
def tabulate : (w : ℕ) → (Values w → Meter ℕ) → Meter (Table w)
  | 0, row => let r := row Fin.elim0; ⟨.leaf r.value, r.work + 1⟩
  | w + 1, row =>
    let low := tabulate w (fun x => row (Fin.cons false x))
    let high := tabulate w (fun x => row (Fin.cons true x))
    ⟨.fork low.value high.value, low.work + high.work + 1⟩

theorem fetch_tabulate (w : ℕ) (row : Values w → Meter ℕ) (x : Values w) :
    ((tabulate w row).value.fetch x).value = (row x).value := by
  induction w with
  | zero => rw [Subsingleton.elim x Fin.elim0]; rfl
  | succ w ih =>
    have hx := Fin.cons_self_tail x
    cases h : x 0 <;> rw [h] at hx <;> simp [tabulate, fetch, h, ih, hx]

theorem tabulate_work (w cap : ℕ) (row : Values w → Meter ℕ) (hr : ∀ x, (row x).work ≤ cap) :
    (tabulate w row).work + 1 ≤ (cap + 2) * 2 ^ w := by
  induction w with
  | zero => simpa [tabulate] using Nat.add_le_add_right (hr Fin.elim0) 2
  | succ w ih =>
    have lo := ih (fun x => row (Fin.cons false x)) (fun x => hr _)
    have hi := ih (fun x => row (Fin.cons true x)) (fun x => hr _)
    simp only [tabulate, pow_succ, ← Nat.mul_assoc]
    omega

def total {w : ℕ} : Table w → Meter ℕ
  | .leaf k => ⟨k, 1⟩
  | .fork low high =>
    let l := low.total
    let h := high.total
    ⟨l.value + h.value, l.work + h.work + 2⟩

theorem total_work {w : ℕ} (table : Table w) : table.total.work + 2 = 3 * 2 ^ w := by
  induction table with
  | leaf => rfl
  | fork low high hl hh =>
    simp only [total, pow_succ, ← Nat.mul_assoc]
    omega

end Table

private theorem sum_heads {n : ℕ} (f : Values (n + 1) → ℕ) :
    ∑ x, f x = (∑ x : Values n, f (Fin.cons false x)) + ∑ x : Values n, f (Fin.cons true x) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f, Fintype.sum_prod_type,
    Fintype.sum_bool]
  exact Nat.add_comm _ _

private theorem sum_empty (f : Values 0 → ℕ) : ∑ x, f x = f Fin.elim0 := by
  rw [Fintype.sum_unique]
  exact congrArg f (Subsingleton.elim _ _)

theorem Table.total_eq_sum {w : ℕ} (table : Table w) :
    table.total.value = ∑ x : Values w, (table.fetch x).value := by
  induction table with
  | leaf k => simp [Table.total, Table.fetch, Fintype.card_fun]
  | fork low high hl hh => rw [sum_heads]; simp [Table.total, Table.fetch, hl, hh]

/-- Put a value at position i, keeping every other live variable in order. -/
def place {w : ℕ} {α : Type} (i : Fin (w + 1)) (v : α) (x : Fin w → α) : Fin (w + 1) → α :=
  Fin.insertNth (α := fun _ => α) i v x

private theorem comp_place {w : ℕ} {α β : Type} (f : α → β) (i : Fin (w + 1))
    (v : α) (x : Fin w → α) : f ∘ place i v x = place i (f v) (f ∘ x) := by
  funext j
  cases j using i.succAboveCases <;> simp [place, Function.comp_def]

def scan {w : ℕ} (x : Values w) : CNF.Clause (Fin w) → Meter Bool
  | [] => ⟨false, 0⟩
  | (i, sign) :: c =>
    if x i == sign then ⟨true, 1⟩ else
      let rest := scan x c
      ⟨rest.value, rest.work + 1⟩

private theorem scan_spec {w : ℕ} (x : Values w) (c : CNF.Clause (Fin w)) :
    (scan x c).value = c.eval x ∧ (scan x c).work ≤ c.length := by
  induction c with
  | nil => simp [scan]
  | cons lit c ih =>
    obtain ⟨i, b⟩ := lit
    cases h : x i == b <;> simp [scan, h, ih.1, ih.2]

private def filterRow {w : ℕ} (c : CNF.Clause (Fin w)) (table : Table w) (x : Values w) : Meter ℕ :=
  let check := scan x c
  if check.value then
    let entry := table.fetch x
    ⟨entry.value, check.work + entry.work⟩
  else ⟨0, check.work⟩

private def sumRow {w : ℕ} (i : Fin (w + 1)) (table : Table (w + 1)) (x : Values w) : Meter ℕ :=
  let low := table.fetch (place i false x)
  let high := table.fetch (place i true x)
  ⟨low.value + high.value, low.work + high.work + 1⟩

/-- w counts live variables and h counts forgotten ones. A clause can only
mention live positions. Each fresh variable is distinct from all earlier ones. -/
inductive Program : ℕ → ℕ → Type where
  | start (w : ℕ) : Program w 0
  | fresh {w h : ℕ} (p : Program w h) : Program (w + 1) h
  | check {w h : ℕ} (p : Program w h) (clause : CNF.Clause (Fin w)) : Program w h
  | forget {w h : ℕ} (i : Fin (w + 1)) (p : Program (w + 1) h) : Program w (h + 1)

namespace Program

def run {w h : ℕ} : Program w h → Meter (Table w)
  | .start w => Table.tabulate w (fun _ => ⟨1, 0⟩)
  | .fresh p =>
    let old := p.run
    ⟨.fork old.value old.value, old.work + 1⟩
  | .check p c =>
    let old := p.run
    let next := Table.tabulate _ (filterRow c old.value)
    ⟨next.value, old.work + next.work⟩
  | .forget i p =>
    let old := p.run
    let next := Table.tabulate _ (sumRow i old.value)
    ⟨next.value, old.work + next.work⟩

def count {w h : ℕ} (p : Program w h) : Meter ℕ :=
  let rows := p.run
  let total := rows.value.total
  ⟨total.value, rows.work + total.work⟩

/-- Reconstruct an ordinary CNF under supplied names for the live and
forgotten variables. Forgetting puts the most recently eliminated bit first. -/
def emit {α : Type} {w h : ℕ} : Program w h → (Fin w → α) → (Fin h → α) → CNF α
  | .start _, _, _ => []
  | .fresh p, live, past => p.emit (Fin.tail live) past
  | .check p c, live, past => c.relabel live :: p.emit live past
  | .forget i p, live, past => p.emit (place i (past 0) live) (Fin.tail past)

def valid {w h : ℕ} : Program w h → Values w → Values h → Bool
  | .start _, _, _ => true
  | .fresh p, live, past => p.valid (Fin.tail live) past
  | .check p c, live, past => c.eval live && p.valid live past
  | .forget i p, live, past => p.valid (place i (past 0) live) (Fin.tail past)

theorem eval_emit {w h : ℕ} {α : Type} (p : Program w h) (live : Fin w → α)
    (past : Fin h → α) (x : α → Bool) :
    (p.emit live past).eval x = p.valid (x ∘ live) (x ∘ past) := by
  induction p with
  | start => rfl
  | fresh p ih => exact ih _ _
  | check p c ih => simp [emit, valid, ih]
  | forget i p ih =>
    simp only [emit, valid, ih, comp_place]
    rfl

/-- Each table row counts every assignment to the discarded variables that
remains compatible with this live row. In particular duplicated rows contribute twice. -/
theorem row_count {w h : ℕ} (p : Program w h) (x : Values w) :
    (p.run.value.fetch x).value = ∑ y : Values h, if p.valid x y then 1 else 0 := by
  induction p with
  | start w => simp [run, valid, Table.fetch_tabulate, Fintype.card_fun]
  | fresh p ih => cases hb : x 0 <;> simp [run, valid, Table.fetch, hb, ih]
  | check p c ih =>
    simp only [run, Table.fetch_tabulate, filterRow, valid, (scan_spec x c).1]
    by_cases hc : c.eval x = true
    · simp [hc, ih]
    · simp [Bool.eq_false_iff.mpr hc]
  | forget i p ih =>
    rw [sum_heads]
    simp [run, valid, Table.fetch_tabulate, sumRow, ih]

theorem row_le {w h : ℕ} (p : Program w h) (x : Values w) :
    (p.run.value.fetch x).value ≤ 2 ^ h := by
  rw [row_count]
  calc
    _ ≤ ∑ _ : Values h, 1 := Finset.sum_le_sum fun y _ => by cases p.valid x y <;> decide
    _ = 2 ^ h := by simp [Fintype.card_fun]

theorem count_spec {w h : ℕ} (p : Program w h) :
    p.count.value = ∑ x : Values w, ∑ y : Values h, if p.valid x y then 1 else 0 := by
  simp [count, Table.total_eq_sum, row_count]

/-- A permutation can name the eliminated variables in any prescribed order.
The schedule can be checked by structural equality with the input CNF. -/
theorem scheduled_count_order {n : ℕ} (p : Program 0 n) (order : Fin n ≃ Fin n)
    (f : CNF (Fin n)) (matchInput : p.emit Fin.elim0 order = f) :
    p.count.value = (Finset.univ.filter (fun a : Values n => f.eval a = true)).card := by
  let pull : Values n ≃ Values n := {
    toFun := fun a => a ∘ order
    invFun := fun a => a ∘ order.symm
    left_inv := fun a => by funext i; simp
    right_inv := fun a => by funext i; simp }
  have hev (a : Values n) : f.eval a = p.valid Fin.elim0 (pull a) := by
    rw [← matchInput, eval_emit]
    congr 1
    exact Subsingleton.elim _ _
  rw [count_spec, sum_empty]
  calc
    _ = ∑ a : Values n, if p.valid Fin.elim0 (pull a) then 1 else 0 :=
      (pull.sum_comp (fun a => if p.valid Fin.elim0 a then 1 else (0 : ℕ))).symm
    _ = _ := by simp [← hev]

theorem scheduled_count {n : ℕ} (p : Program 0 n) (f : CNF (Fin n))
    (matchInput : p.emit Fin.elim0 id = f) :
    p.count.value = (Finset.univ.filter (fun a : Values n => f.eval a = true)).card :=
  p.scheduled_count_order (Equiv.refl _) f matchInput

theorem scheduled_decision {n : ℕ} (p : Program 0 n) (f : CNF (Fin n))
    (matchInput : p.emit Fin.elim0 id = f) : 0 < p.count.value ↔ ∃ a, f.eval a = true := by
  rw [p.scheduled_count f matchInput, Finset.card_pos]
  simp [Finset.Nonempty]

/-- Any finite CNF has an executable full-width baseline, retaining every variable. -/
def allLive {n : ℕ} : CNF (Fin n) → Program n 0
  | [] => .start n
  | c :: f => .check (allLive f) c

theorem allLive_emit {n : ℕ} (f : CNF (Fin n)) : (allLive f).emit id Fin.elim0 = f := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [allLive, emit, ih]

theorem allLive_count {n : ℕ} (f : CNF (Fin n)) :
    (allLive f).count.value = (Finset.univ.filter (fun a : Values n => f.eval a = true)).card := by
  have hev (a : Values n) : f.eval a = (allLive f).valid a Fin.elim0 := by
    calc
      _ = ((allLive f).emit id Fin.elim0).eval a := congrArg _ (allLive_emit f).symm
      _ = _ := by rw [eval_emit]; congr 1; exact Subsingleton.elim _ _
  rw [count_spec]
  calc
    _ = ∑ a : Values n, if f.eval a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      rw [sum_empty, hev]
    _ = _ := by simp

/-- Maximum number of simultaneously live variables at any instruction. -/
def width {w h : ℕ} : Program w h → ℕ
  | .start w => w
  | @fresh w _ p => max (w + 1) p.width
  | .check p _ => p.width
  | .forget _ p => p.width

/-- Input units count initial variable declarations, instructions and clause literals. -/
def size {w h : ℕ} : Program w h → ℕ
  | .start w => w + 1
  | .fresh p => p.size + 1
  | .check p c => p.size + (c.length + 1)
  | .forget _ p => p.size + 1

/-- One unit per ordinary CNF clause and one per literal occurrence. -/
def clauseUnits {α : Type} : CNF α → ℕ
  | [] => 0
  | c :: f => c.length + 1 + clauseUnits f

theorem size_accounted {w h : ℕ} {α : Type} (p : Program w h) (live : Fin w → α)
    (past : Fin h → α) : p.size = w + 2 * h + 1 + clauseUnits (p.emit live past) := by
  induction p with
  | start => simp [size, emit, clauseUnits]
  | fresh p ih =>
    have := ih (Fin.tail live) past
    simp only [size, emit]
    omega
  | check p c ih =>
    have := ih live past
    simp only [size, emit, clauseUnits, CNF.Clause.relabel, List.length_map]
    omega
  | forget i p ih =>
    have := ih (place i (past 0) live) (Fin.tail past)
    simp only [size, emit]
    omega

theorem live_le_width {w h : ℕ} (p : Program w h) : w ≤ p.width := by
  induction p with
  | start => rfl
  | fresh => exact le_max_left _ _
  | check _ _ ih => exact ih
  | forget i p ih => change _ ≤ p.width; omega

theorem variables_lt_size {w h : ℕ} (p : Program w h) : w + h < p.size := by
  induction p <;> simp_all [size] <;> omega

theorem width_le_size {w h : ℕ} (p : Program w h) : p.width ≤ p.size := by
  induction p with
  | start => simp [width, size]
  | fresh p ih =>
    have := p.variables_lt_size
    simp only [width, size, max_le_iff]
    constructor <;> omega
  | check p c ih => simp only [width, size]; omega
  | forget i p ih => simp only [width, size]; omega

theorem count_le {w h : ℕ} (p : Program w h) : p.count.value ≤ 2 ^ (w + h) := by
  rw [count_spec]
  calc
    _ ≤ ∑ _ : Values w, 2 ^ h := Finset.sum_le_sum fun x _ => by rw [← row_count]; exact p.row_le x
    _ = _ := by simp [Fintype.card_fun, pow_add]

private theorem filterRow_work {w : ℕ} (c : CNF.Clause (Fin w)) (table : Table w) (x : Values w) :
    (filterRow c table x).work ≤ c.length + (w + 1) := by
  have hs := (scan_spec x c).2
  by_cases yes : (scan x c).value = true <;> simp [filterRow, yes, Table.fetch_work] <;> omega

private theorem sumRow_work {w : ℕ} (i : Fin (w + 1)) (table : Table (w + 1)) (x : Values w) :
    (sumRow i table x).work ≤ 2 * (w + 2) + 1 := by
  simp only [sumRow, Table.fetch_work]
  omega

private def scale (W : ℕ) := (2 * W + 8) * 2 ^ W

private theorem stage_le {w W a b : ℕ} (hw : w ≤ W) (hab : a ≤ b) :
    a * 2 ^ w ≤ b * 2 ^ W := Nat.mul_le_mul hab (Nat.pow_le_pow_right (by decide) hw)

private theorem run_work {w h : ℕ} (p : Program w h) (W : ℕ) (fits : p.width ≤ W) :
    p.run.work ≤ p.size * scale W := by
  induction p with
  | start w =>
    have small := Table.tabulate_work w 0 (fun _ => ⟨1, 0⟩) (fun _ => le_refl _)
    change (Table.tabulate w (fun _ => ⟨1, 0⟩)).work ≤ (w + 1) * scale W
    calc
      _ ≤ 2 * 2 ^ w := by simpa using (Nat.le_succ _).trans small
      _ ≤ scale W := stage_le fits (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)
  | fresh p ih =>
    obtain ⟨_, hp⟩ := max_le_iff.mp fits
    change p.run.work + 1 ≤ (p.size + 1) * scale W
    rw [Nat.add_mul, Nat.one_mul]
    have hscale : 0 < scale W := by unfold scale; positivity
    exact Nat.add_le_add (ih hp) hscale
  | @check w h p c ih =>
    have hw := p.live_le_width.trans fits
    have small := Table.tabulate_work w (c.length + (w + 1)) (filterRow c p.run.value)
      (filterRow_work c p.run.value)
    change p.run.work + (Table.tabulate w (filterRow c p.run.value)).work ≤
      (p.size + (c.length + 1)) * scale W
    rw [Nat.add_mul]
    apply Nat.add_le_add (ih fits)
    calc
      _ ≤ (c.length + (w + 1) + 2) * 2 ^ w := (Nat.le_succ _).trans small
      _ ≤ ((c.length + 1) * (2 * W + 8)) * 2 ^ W := by
        apply stage_le hw
        rw [Nat.add_mul, Nat.one_mul]
        have := Nat.le_mul_of_pos_right c.length (by omega : 0 < 2 * W + 8)
        omega
      _ = _ := Nat.mul_assoc _ _ _
  | @forget w h i p ih =>
    have hw := p.live_le_width.trans fits
    have small := Table.tabulate_work w (2 * (w + 2) + 1) (sumRow i p.run.value)
      (sumRow_work i p.run.value)
    change p.run.work + (Table.tabulate w (sumRow i p.run.value)).work ≤ (p.size + 1) * scale W
    rw [Nat.add_mul, Nat.one_mul]
    apply Nat.add_le_add (ih fits)
    exact ((Nat.le_succ _).trans small).trans (stage_le (by omega : w ≤ W) (by omega))

/-- End-to-end logical work includes terminal summation over any still-live variables. -/
theorem count_work_le {w h : ℕ} (p : Program w h) :
    p.count.work ≤ (p.size + 1) * ((2 * p.width + 8) * 2 ^ p.width) := by
  change p.run.work + p.run.value.total.work ≤ (p.size + 1) * scale p.width
  rw [Nat.add_mul, Nat.one_mul]
  apply Nat.add_le_add (p.run_work p.width le_rfl)
  have hcost := Table.total_work p.run.value
  exact (show p.run.value.total.work ≤ 3 * 2 ^ w by omega).trans
    (stage_le p.live_le_width (by omega))

/-- A fixed multiple of floor(log₂ size) yields an explicit polynomial in the input units. -/
theorem logarithmic_width_work {w h : ℕ} (p : Program w h) (k : ℕ)
    (narrow : p.width ≤ k * p.size.log2) :
    p.count.work ≤ (p.size + 1) * ((2 * p.size + 8) * p.size ^ k) := by
  have hs := p.variables_lt_size
  have hpow : 2 ^ p.size.log2 ≤ p.size := (Nat.le_log2 (by omega)).mp le_rfl
  have hwidth : 2 ^ p.width ≤ p.size ^ k := calc
    _ ≤ 2 ^ (p.size.log2 * k) := Nat.pow_le_pow_right (by decide) (by simpa [Nat.mul_comm] using narrow)
    _ = (2 ^ p.size.log2) ^ k := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left hpow k
  exact p.count_work_le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (by have := p.width_le_size; omega) hwidth))

/-- A pinned endpoint followed by pairwise equality checks along a path.
At each edge the new endpoint is introduced, checked and retained. -/
def pinnedChain : (k : ℕ) → Program 1 k
  | 0 => .check (.start 1) [(0, true)]
  | k + 1 =>
    let old := (pinnedChain k).fresh
    let forward := old.check [(0, false), (1, true)]
    .forget 1 (forward.check [(1, false), (0, true)])

def pinnedPath (k : ℕ) : Program 0 (k + 1) := .forget 0 (pinnedChain k)

theorem pinnedChain_valid (k : ℕ) (x : Values 1) (y : Values k) :
    (pinnedChain k).valid x y = true ↔ x 0 = true ∧ ∀ i, y i = true := by
  induction k generalizing x with
  | zero => simp [pinnedChain, valid]
  | succ k ih =>
    simp only [pinnedChain, valid, Bool.and_eq_true, ih]
    rw [Fin.forall_fin_succ]
    have hzero (b : Bool) : place (1 : Fin 2) b x 0 = x 0 := rfl
    have hone (b : Bool) : place (1 : Fin 2) b x 1 = b := rfl
    have htail (b : Bool) : Fin.tail (place (1 : Fin 2) b x) 0 = b := rfl
    cases hx : x 0 <;> cases hy : y 0 <;>
      simp [CNF.Clause.eval, hzero, hone, htail, hx, hy, Fin.tail]

theorem pinnedPath_models (k : ℕ) (a : Values (k + 1)) :
    ((pinnedPath k).emit Fin.elim0 id).eval a = true ↔ a = fun _ => true := by
  rw [eval_emit]
  change (pinnedChain k).valid (place 0 (a 0) (a ∘ Fin.elim0)) (Fin.tail a) = true ↔ _
  rw [pinnedChain_valid]
  constructor
  · rintro ⟨ha, ht⟩
    funext i
    cases i using Fin.cases with
    | zero => exact ha
    | succ j => exact ht j
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩

theorem pinnedPath_count (k : ℕ) : (pinnedPath k).count.value = 1 := by
  rw [scheduled_count (pinnedPath k) _ rfl]
  suffices he : (Finset.univ.filter (fun a : Values (k + 1) =>
      ((pinnedPath k).emit Fin.elim0 id).eval a = true)) = {fun _ => true} by
    rw [he, Finset.card_singleton]
  ext a
  simp [pinnedPath_models]

theorem pinnedPath_width (k : ℕ) : (pinnedPath k).width ≤ 2 := by
  change (pinnedChain k).width ≤ 2
  induction k with
  | zero => decide
  | succ k ih => simpa [pinnedChain, width] using ih

theorem pinnedPath_size (k : ℕ) : (pinnedPath k).size = 8 * k + 5 := by
  suffices hc : (pinnedChain k).size = 8 * k + 4 by simp [pinnedPath, size, hc]
  induction k with
  | zero => rfl
  | succ k ih => simp [pinnedChain, size, ih, Nat.mul_succ]

theorem pinnedPath_work (k : ℕ) : (pinnedPath k).count.work ≤ (8 * k + 6) * 48 := by
  apply (pinnedPath k).count_work_le.trans
  rw [pinnedPath_size]
  apply Nat.mul_le_mul_left
  have hw := pinnedPath_width k
  exact stage_le (W := 2) hw (by omega : 2 * (pinnedPath k).width + 8 ≤ 12)

/-- The sparse path gives precisely the witnesses of the earlier thermal barrier instance. -/
theorem same_witnesses_as_dense (k : ℕ) (pin : Fin (k + 1)) (a : Values (k + 1)) :
    ((pinnedPath k).emit Fin.elim0 id).eval a = true ↔ (Metropolis.formula pin).eval a = true := by
  rw [pinnedPath_models, Metropolis.models_iff]
  rfl

private def names {α : Type} [DecidableEq α] (c : CNF.Clause α) : Finset α :=
  (c.map Prod.fst).toFinset

private theorem relabel_names {α : Type} [DecidableEq α] {w : ℕ} (c : CNF.Clause (Fin w))
    (live : Fin w → α) : (names (c.relabel live)).card ≤ w := by
  have sub : names (c.relabel live) ⊆ Finset.univ.image live := by
    intro j hj
    simp only [names, List.mem_toFinset, CNF.Clause.relabel, List.mem_map] at hj
    obtain ⟨_, ⟨⟨i, sign⟩, _, rfl⟩, rfl⟩ := hj
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp))

/-- Every tested clause fits in the live table, even under arbitrary renaming. -/
theorem clause_fits {w h : ℕ} {α : Type} [DecidableEq α] (p : Program w h)
    (live : Fin w → α) (past : Fin h → α) {c : CNF.Clause α} (hc : c ∈ p.emit live past) :
    (c.map Prod.fst).toFinset.card ≤ p.width := by
  induction p with
  | start => simp [emit] at hc
  | fresh p ih => exact (ih _ _ hc).trans (le_max_right _ _)
  | check p d ih =>
    rcases List.mem_cons.mp hc with rfl | htail
    · exact (relabel_names d live).trans p.live_le_width
    · exact ih _ _ htail
  | forget _ p ih => exact ih _ _ hc

def fullClause (n : ℕ) : CNF.Clause (Fin n) := (List.finRange n).map (fun i => (i, true))

/-- One ordinary disjunction can force all variables live in every structurally
matching schedule. Clause reordering and variable renaming still obey this bound. -/
theorem fullClause_width {n : ℕ} (p : Program 0 n) (order : Fin n ≃ Fin n)
    (matchInput : p.emit Fin.elim0 order = [fullClause n]) : n ≤ p.width := by
  have hc := p.clause_fits Fin.elim0 order (c := fullClause n) (by simp [matchInput])
  have hvars : ((fullClause n).map Prod.fst).toFinset = Finset.univ := by
    ext i
    simp [fullClause]
  simpa [hvars] using hc

theorem fullClause_has_witness (n : ℕ) :
    CNF.eval (fun _ : Fin (n + 1) => true) [fullClause (n + 1)] = true := by
  simp [fullClause, CNF.Clause.eval]

end Program

end PhysicalPnp.Frontier
