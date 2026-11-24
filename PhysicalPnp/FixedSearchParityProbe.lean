import PhysicalPnp.FixedSearchProgram
import PhysicalPnp.QuantumRawParityChain

/-! Record the independent signs inspected while an ordinary numbered guest runs
on a serialized parity-chain SAT input. Its initial tape has the actual input
delimiter and two infinite blank tails. A prior write hides the original cell. -/
namespace PhysicalPnp.FixedSearch.ParityProbe

open QuantumRawParity (Bits Source word)

private def mark (s : Mark) := (ConeLoader.markIndex s).val

/-- A tape read returns either a known guest symbol or one signed input bit. -/
inductive Cell (m : ℕ) where
  | known (symbol : ℕ)
  | sign (site : Fin m) (inverted : Bool)
  deriving DecidableEq

def Cell.value (c : Cell m) (x : Bits m) : ℕ :=
  match c with
  | .known k => k
  | .sign i inv => mark (.bit (x i ^^ inv))

def Cell.sites : Cell m → Finset (Fin m)
  | .known _ => ∅
  | .sign i _ => {i}

private theorem same_value (c : Cell m) (x y : Bits m) (agree : ∀ i ∈ c.sites, y i = x i) :
    c.value y = c.value x := by
  cases c with
  | known k => rfl
  | sign i inv => simp only [Cell.value, agree i (Finset.mem_singleton_self i)]

private theorem one_site (c : Cell m) : c.sites.card ≤ 1 := by cases c <;> simp [Cell.sites]

private def encode : Source m → Cell m
  | .fixed b => .known (mark (.bit b))
  | .literal i inv => .sign i inv

private theorem encode_value (s : Source m) (x : Bits m) :
    (encode s).value x = mark (.bit (s.read x)) := by cases s <;> rfl

private def atOr (xs : List α) (default : α) (i : ℤ) : α :=
  if i < 0 then default else xs[i.toNat]?.getD default

private theorem atOr_map (f : α → β) (xs : List α) (default : α) (i : ℤ) :
    f (atOr xs default i) = atOr (xs.map f) (f default) i := by
  by_cases neg : i < 0
  · simp [atOr, neg]
  · simp only [atOr, neg, if_false, List.getElem?_map]
    cases xs[i.toNat]? <;> rfl

/-- The final delimiter and every square outside the file have no hidden sign. -/
def initialCell (m : ℕ) (i : ℤ) : Cell m :=
  atOr ((QuantumRawParity.layout m).map encode ++ [.known (mark .delimiter)])
    (.known (mark .blank)) i

theorem initial_value (x : Bits m) (i : ℤ) :
    (initialCell m i).value x = mark (PhysicalPnp.layout (word x) [] i) := by
  have image : (((QuantumRawParity.layout m).map encode ++ [Cell.known (mark .delimiter)]).map
      (fun c : Cell m => c.value x)) = (((word x).map Mark.bit ++ [Mark.delimiter]).map mark) := by
    rw [← QuantumRawParity.spelling x]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
      Function.comp_def, encode_value]
    rfl
  rw [initialCell, atOr_map (fun c : Cell m => c.value x) _ _ i, image]
  change atOr (((word x).map Mark.bit ++ [Mark.delimiter]).map mark) (mark .blank) i = _
  rw [← atOr_map mark]
  simp [atOr, PhysicalPnp.layout]

/-- Guest writes have priority in reverse chronological order, including arbitrary work symbols. -/
def cell (m : ℕ) (i : ℤ) : List (ℤ × ℕ) → Cell m
  | [] => initialCell m i
  | (j,s) :: rest => if i = j then .known s else cell m i rest

theorem cell_value (x : Bits m) (i : ℤ) (writes : List (ℤ × ℕ)) :
    (cell m i writes).value x = Program.readCell (word x) i writes := by
  induction writes with
  | nil => exact initial_value x i
  | cons js rest ih =>
    rcases js with ⟨j,s⟩
    by_cases eq : i = j
    · simp [cell, Program.readCell, eq, Cell.value]
    · simpa only [cell, Program.readCell, eq, if_false] using ih

/-- With the current write log fixed, a sign is listed exactly when toggling it
changes the numerical symbol the guest would read from this tape square. -/
theorem cell_sensitive (x : Bits m) (j : Fin m) (i : ℤ) (writes : List (ℤ × ℕ)) :
    j ∈ (cell m i writes).sites ↔
      Program.readCell (word (ClauseOverlapLadder.toggle x j)) i writes ≠ Program.readCell (word x) i writes := by
  rw [← cell_value, ← cell_value]
  cases cell m i writes with
  | known k => simp [Cell.sites, Cell.value]
  | sign site inv =>
    by_cases same : site = j
    · subst site
      have inj : Function.Injective (fun b : Bool => mark (.bit b)) :=
        fun _ _ h => Mark.bit.inj (ConeLoader.markIndex.injective (Fin.ext h))
      simp only [Cell.sites, Finset.mem_singleton, true_iff, Cell.value, ClauseOverlapLadder.toggle, if_pos rfl]
      intro h
      have bits := inj h
      cases hbit : x j <;> cases inv <;> simp [hbit] at bits
    · simp [Cell.sites, Cell.value, ClauseOverlapLadder.toggle, same, Ne.symm same]

/-- Execute one transition and retain the source of its read, if it was an input sign. -/
def tick (tab : Program.Table) (x : Bits m) (s : Program.State) : Program.State × Finset (Fin m) :=
  match s.pc with
  | 0 | 1 => (s, ∅)
  | q+2 =>
    let c := cell m s.pos s.writes
    let op := Program.lookup tab q (c.value x)
    (⟨op.next, s.pos + op.move.offset, (s.pos, op.write)::s.writes⟩, c.sites)

theorem tick_state (tab : Program.Table) (x : Bits m) (s : Program.State) :
    (tick tab x s).1 = Program.step tab (word x) s := by
  rcases h : s.pc with _|_|q <;> simp [tick, Program.step, h, cell_value]

private theorem tick_card (tab : Program.Table) (x : Bits m) (s : Program.State) :
    (tick tab x s).2.card ≤ 1 := by
  rcases h : s.pc with _|_|q <;> simp [tick, h, one_site]

private theorem tick_stable (tab : Program.Table) (x y : Bits m) (s : Program.State)
    (agree : ∀ i ∈ (tick tab x s).2, y i = x i) : tick tab y s = tick tab x s := by
  rcases h : s.pc with _|_|q
  · simp [tick, h]
  · simp [tick, h]
  · simp only [tick, h] at agree ⊢
    rw [same_value _ x y agree]

/-- One pass carries the actual guest state and the set of distinct signs observed so far. -/
def trace (tab : Program.Table) (x : Bits m) : ℕ → Program.State × Finset (Fin m)
  | 0 => (Program.initial, ∅)
  | u+1 =>
    let prev := trace tab x u
    let next := tick tab x prev.1
    (next.1, prev.2 ∪ next.2)

def observed (tab : Program.Table) (u : ℕ) (x : Bits m) : Finset (Fin m) := (trace tab x u).2

theorem state_eq (tab : Program.Table) (u : ℕ) (x : Bits m) :
    (trace tab x u).1 = Program.run tab (word x) u := by
  induction u with
  | zero => rfl
  | succ u ih => simp only [trace, Program.run, tick_state, ih]

theorem card_le (tab : Program.Table) (u : ℕ) (x : Bits m) : (observed tab u x).card ≤ u := by
  induction u with
  | zero => simp [observed, trace]
  | succ u ih =>
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add ih (tick_card tab x _))

/-- Replaying a compatible input reproduces the entire write log and the observed set. -/
theorem replay (tab : Program.Table) (u : ℕ) (x y : Bits m)
    (agree : ∀ i ∈ observed tab u x, y i = x i) : trace tab y u = trace tab x u := by
  induction u with
  | zero => rfl
  | succ u ih =>
    let prev := trace tab x u
    change ∀ i ∈ prev.2 ∪ (tick tab x prev.1).2, y i = x i at agree
    have prior := ih (fun i hi => agree i (Finset.mem_union_left _ hi))
    have next := tick_stable tab x y prev.1 (fun i hi => agree i (Finset.mem_union_right _ hi))
    simp only [trace, prior]
    rw [next]

theorem stable (tab : Program.Table) (u : ℕ) (x y : Bits m)
    (agree : ∀ i ∈ observed tab u x, y i = x i) :
    observed tab u y = observed tab u x ∧ Program.answer tab u (word y) = Program.answer tab u (word x) := by
  have same := replay tab u x y agree
  refine ⟨congrArg Prod.snd same, ?_⟩
  simp only [Program.answer, ← state_eq]
  rw [same]

/-- When the guest is the catalog image of an ordinary machine, its full
native timed control also replays, including live controls at the timeout. -/
theorem native_replay (M : Machine) (u : ℕ) (x y : Bits m)
    (agree : ∀ i ∈ observed (Program.source M) u x, y i = x i) :
    (M.run (M.initial (word y) []) u).control = (M.run (M.initial (word x) []) u).control := by
  have h := congrArg (fun s => s.1.pc) (replay (Program.source M) u x y agree)
  simp only [state_eq, Program.native] at h
  have inj : Function.Injective (Program.label (q:=M.extraStates)) := by
    intro c d same
    cases c with
    | halt a => cases d with
      | halt b => cases a <;> cases b <;> simp_all [Program.label]
      | live j => cases a <;> simp [Program.label] at same
    | live i => cases d with
      | halt b => cases b <;> simp [Program.label] at same
      | live j =>
        exact congrArg Control.live (Fin.ext (Nat.add_right_cancel same))
  exact inj h

end PhysicalPnp.FixedSearch.ParityProbe
