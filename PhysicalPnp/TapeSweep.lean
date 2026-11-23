import PhysicalPnp.Locality
import Mathlib.Logic.Equiv.Fin.Basic

/-! A single tape head contracts a finite radius-one cone in alternating directions. -/

namespace PhysicalPnp.TapeSweep

private abbrev Memory (S : Type) := Option (S ⊕ S × S)

private def alphabet (k : ℕ) := 2*(k+k*k+1)

private def stateIndex {S : Type} (e : S ≃ Fin k) :
    Bool × Memory S ≃ Fin (alphabet k) :=
  let pair := (e.prodCongr e).trans finProdFinEquiv
  let mem := ((e.sumCongr pair).trans finSumFinEquiv).optionCongr.trans (finSuccEquiv _).symm
  (finTwoEquiv.symm.prodCongr mem).trans finProdFinEquiv

private def code {S : Type} (e : S ≃ Fin k) : Bool → Memory S → Fin (alphabet k+1)
  | true, none => 0
  | d, m => (stateIndex e (d,m)).succ

private def decode {S : Type} (e : S ≃ Fin k) : Fin (alphabet k+1) → Bool × Memory S :=
  Fin.cases (true,none) (stateIndex e).symm

@[simp] private theorem decode_code {S : Type} (e : S ≃ Fin k) (d : Bool) (m : Memory S) :
    decode e (code e d m) = (d,m) := by
  cases d <;> cases m <;> simp [code, decode]

private def move (right : Bool) : Direction := if right then .right else .left

def stride (right : Bool) : ℤ := if right then 1 else -1

@[simp] private theorem move_offset (r : Bool) : (move r).offset = stride r := by cases r <;> rfl

@[simp] private theorem flip_stride (r : Bool) : stride (!r) = -stride r := by cases r <;> rfl

/-- Finite control reverses the order of the rule's arguments on westward scans. -/
def oriented {S : Type} (rule : Rule S) (right : Bool) (a b c : S) :=
  if right then rule a b c else rule c b a

private def advance {S : Type} : Memory S → S → Memory S
  | none, c => some (.inl c)
  | some (.inl b), c => some (.inr (b,c))
  | some (.inr (_,b)), c => some (.inr (b,c))

private def emit {S : Type} (e : S ≃ Fin k) (rule : Rule S) (r : Bool) : Memory S → S → Symbol k
  | some (.inr (a,b)), c => .inr (e (oriented rule r a b c))
  | _, _ => .inl .delimiter

private def action {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (r : Bool) (m : Memory S) (symbol : Symbol k) : Action (alphabet k) k :=
  match symbol with
  | .inr z => ⟨move r, .live (code e r (advance m (e.symm z))), emit e rule r m (e.symm z)⟩
  | .inl _ => match m with
    | none => ⟨.stay, .halt false, symbol⟩
    | some (.inl a) => ⟨.stay, .halt (read a), symbol⟩
    | some (.inr _) => ⟨move (!r), .live (code e (!r) none), symbol⟩

/-- A fixed finite transition table, independent of row length and requested deadline. -/
def machine {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool) : Machine where
  workSymbols := k
  extraStates := alphabet k
  transition q symbol :=
    let (r,m) := decode e q
    action e rule read r m symbol

abbrev Tape (k : ℕ) := ℤ → Symbol k

/-- A row of work symbols followed by an end marker in the scan direction.
The surrounding tape is unrestricted. -/
def RowAt {S : Type} (e : S ≃ Fin k) (tape : Tape k) (right : Bool) (p : ℤ) : List S → Prop
  | [] => tape p = .inl .delimiter
  | a :: tail => tape p = .inr (e a) ∧ RowAt e tape right (p+stride right) tail

private def cfg {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (a : Tape k) (p : ℤ) (r : Bool) (m : Memory S) : (machine e rule read).Config :=
  ⟨p, .live (code e r m), a⟩

/-- Entry condition for the next sweep, including its scan direction. -/
def Ready {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (c : (machine e rule read).Config) (r : Bool) (xs : List S) : Prop :=
  c.control = .live (code e r none) ∧ RowAt e c.tape r c.pos xs

private theorem row_update_behind {S : Type} (e : S ≃ Fin k) (r : Bool) (a : Tape k)
    (u : ℤ) (sym : Symbol k) (xs : List S) {p : ℤ}
    (behind : if r then u < p else p < u) (row : RowAt e a r p xs) :
    RowAt e (Function.update a u sym) r p xs := by
  have diff : p ≠ u := by cases r <;> simp_all <;> omega
  induction xs generalizing p with
  | nil => simpa [RowAt, Function.update_of_ne diff] using row
  | cons x xs ih =>
    refine ⟨by simpa [Function.update_of_ne diff] using row.1, ?_⟩
    apply ih (p := p+stride r)
    all_goals first | exact row.2 | (cases r <;> simp_all [stride] <;> omega)

private theorem forward_tail {S : Type} (e : S ≃ Fin k) {r : Bool} {a : Tape k} {p : ℤ}
    {x : S} {xs : List S} (row : RowAt e a r p (x::xs)) (sym : Symbol k) :
    RowAt e (Function.update a p sym) r (p+stride r) xs :=
  row_update_behind e r a p sym xs (by cases r <;> simp [stride]) row.2

private theorem reverse_cons {S : Type} (e : S ≃ Fin k) {r : Bool} {a : Tape k} {p : ℤ}
    {xs : List S} (row : RowAt e a (!r) (p-stride r) xs) (x : S) :
    RowAt e (Function.update a p (.inr (e x))) (!r) p (x::xs) := by
  refine ⟨Function.update_self .., ?_⟩
  rw [flip_stride, ← sub_eq_add_neg]
  exact row_update_behind e (!r) a p _ xs (by cases r <;> simp [stride]) row

theorem run_add (M : Machine) (c : M.Config) (n u : ℕ) :
    M.run c (n+u) = M.run (M.run c n) u := by
  induction u with
  | zero => rfl
  | succ u ih => exact congrArg M.step ih

private theorem step_first (M : Machine) (c : M.Config) (n : ℕ) :
    M.run c (n+1) = M.run (M.step c) n := by
  simpa only [Nat.add_comm 1 n, Machine.run] using run_add M c 1 n

private theorem step_data {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (a : Tape k) (p : ℤ) (r : Bool) (m : Memory S) (z : S) (atHead : a p = .inr (e z)) :
    (machine e rule read).step (cfg e rule read a p r m) =
      cfg e rule read (Function.update a p (emit e rule r m z)) (p+stride r) r (advance m z) := by
  simp [cfg, Machine.step, Machine.action, machine, atHead, action]

private theorem step_turn {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (a : Tape k) (p : ℤ) (r : Bool) (l m : S) (atHead : a p = .inl .delimiter) :
    (machine e rule read).step (cfg e rule read a p r (some (.inr (l,m)))) =
      cfg e rule read a (p-stride r) (!r) none := by
  have unchanged : Function.update a p (.inl .delimiter) = a := by
    rw [← atHead, Function.update_eq_self]
  simp [cfg, Machine.step, Machine.action, machine, atHead, action, ← sub_eq_add_neg, unchanged]

private theorem scan_rest {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (r : Bool) (xs : List S) (p : ℤ) (a : Tape k) (l m : S) (acc : List S)
    (ahead : RowAt e a r p xs) (back : RowAt e a (!r) (p-stride r) acc) :
    let c := (machine e rule read).run (cfg e rule read a p r (some (.inr (l,m)))) (xs.length+1)
    c.pos = p+stride r*(xs.length-1 : ℤ) ∧
      Ready e rule read c (!r) (((sweep (oriented rule r) (l::m::xs)).1).reverse ++ acc) := by
  induction xs generalizing p a l m acc with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_sub, mul_neg, mul_one, List.reverse_nil,
      List.nil_append, sweep, Machine.run] at *
    rw [step_turn e rule read a p r l m ahead]
    exact ⟨by simp [cfg, sub_eq_add_neg], rfl, back⟩
  | cons z xs ih =>
    simp only [List.length_cons, step_first _ _ (xs.length+1)]
    rw [step_data e rule read a p r _ z ahead.1]
    let value := oriented rule r l m z
    have rev := reverse_cons e back value
    have result := ih (p+stride r) (Function.update a p (.inr (e value))) m z (value::acc)
      (forward_tail e ahead _) (by simpa using rev)
    refine ⟨?_, ?_⟩
    · convert result.1 using 1
      push_cast
      ring
    · simpa [sweep, value, List.append_assoc] using result.2

/-- A row of length at least two takes one transition per symbol plus one at its end.
The output is already positioned for the next sweep in the opposite direction. -/
theorem sweep_once {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (c : (machine e rule read).Config) (r : Bool) (l m : S) (xs : List S)
    (entry : Ready e rule read c r (l::m::xs)) :
    let done := (machine e rule read).run c ((l::m::xs).length+1)
    done.pos = c.pos+stride r*(xs.length+1 : ℤ) ∧
      Ready e rule read done (!r) ((sweep (oriented rule r) (l::m::xs)).1.reverse) := by
  rcases c with ⟨p,q,a⟩
  obtain ⟨hc, row⟩ := entry
  change q = .live (code e r none) at hc
  subst q
  let p₁ := p+stride r
  let a₁ := Function.update a p (.inl .delimiter)
  let a₂ := Function.update a₁ p₁ (.inl .delimiter)
  have one : RowAt e a₁ r p₁ (m::xs) := forward_tail e row _
  have two : RowAt e a₂ r (p₁+stride r) xs := forward_tail e one _
  have firstTwo :
      (machine e rule read).run (cfg e rule read a p r none) 2 =
        cfg e rule read a₂ (p₁+stride r) r (some (.inr (l,m))) := by
    rw [Machine.run, Machine.run, Machine.run, step_data e rule read a p r none l row.1]
    exact step_data e rule read a₁ p₁ r (some (.inl l)) m one.1
  have back : RowAt e a₂ (!r) (p₁+stride r-stride r) [] := by simp [RowAt, a₂]
  have endScan := scan_rest e rule read r xs (p₁+stride r) a₂ l m [] two back
  change let done := (machine e rule read).run (cfg e rule read a p r none) _
         done.pos = p+stride r*(xs.length+1 : ℤ) ∧
           Ready e rule read done (!r) ((sweep (oriented rule r) (l::m::xs)).1.reverse)
  dsimp only
  rw [show (l::m::xs).length+1 = 2+(xs.length+1) by simp; omega, run_add, firstTwo]
  refine ⟨?_, by simpa using endScan.2⟩
  rw [endScan.1]
  dsimp [p₁]
  ring

/-- Even an empty supplied row has a defined machine outcome. -/
theorem empty_row {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (c : (machine e rule read).Config) (r : Bool) (entry : Ready e rule read c r []) :
    ((machine e rule read).run c 1).control = .halt false := by
  rcases c with ⟨p,q,a⟩
  obtain ⟨hc, edge⟩ := entry
  change q = .live (code e r none) at hc
  change a p = .inl .delimiter at edge
  subst q
  simp [Machine.run, Machine.step, Machine.action, machine, edge, action]

/-- Every tape cell outside the supplied symbols keeps its initial contents for this pass. -/
theorem sweep_outside {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (c : (machine e rule read).Config) (r : Bool) (xs : List S) (entry : Ready e rule read c r xs)
    (site : ℤ) (outside : ∀ j : ℕ, j < xs.length → site ≠ c.pos+stride r*j) :
    ((machine e rule read).run c (xs.length+1)).tape site = c.tape site := by
  have walk (ys : List S) (a : Tape k) (p : ℤ) (m : Memory S) (row : RowAt e a r p ys)
      (away : ∀ j : ℕ, j < ys.length → site ≠ p+stride r*j) :
      ((machine e rule read).run (cfg e rule read a p r m) (ys.length+1)).tape site = a site := by
    induction ys generalizing a p m with
    | nil =>
      change a p = .inl .delimiter at row
      have keep : Function.update a p (.inl .delimiter) = a := by rw [← row, Function.update_eq_self]
      rcases m with _ | (z | ⟨l,b⟩) <;>
        simp [Machine.run, Machine.step, cfg, Machine.action, machine, row, action, keep]
    | cons z zs ih =>
      have here : site ≠ p := by simpa using away 0 (by simp)
      rw [List.length_cons, step_first _ _ (zs.length+1), step_data e rule read a p r m z row.1]
      apply Eq.trans (ih _ _ _ (forward_tail e row _) ?_) (Function.update_of_ne here ..)
      intro j hj
      have later := away (j+1) (by simpa using hj)
      exact fun same => later (same.trans (by push_cast; ring))
  rcases c with ⟨p,q,a⟩
  obtain ⟨hc, row⟩ := entry
  change q = .live (code e r none) at hc
  subst q
  exact walk xs a p none row outside

theorem singleton_row {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (c : (machine e rule read).Config) (r : Bool) (z : S)
    (entry : Ready e rule read c r [z]) :
    (∃ q, ((machine e rule read).run c 1).control = .live q) ∧
      ((machine e rule read).run c 2).control = .halt (read z) := by
  rcases c with ⟨p,q,a⟩
  obtain ⟨hc, row⟩ := entry
  change q = .live (code e r none) at hc
  subst q
  have next := step_data e rule read a p r none z row.1
  have stop : Function.update a p (.inl .delimiter) (p+stride r) = .inl .delimiter :=
    forward_tail (xs := []) e row _
  change (∃ q, ((machine e rule read).step (cfg e rule read a p r none)).control = .live q) ∧
    ((machine e rule read).step ((machine e rule read).step (cfg e rule read a p r none))).control = _
  rw [next]
  refine ⟨⟨_, rfl⟩, ?_⟩
  simp [Machine.step, Machine.action, cfg, machine, emit, advance, stop, action]

/-- Cells of an infinite line in the order in which the tape head will see them. -/
def span {S : Type} (line : ℤ → S) (r : Bool) (p : ℤ) : ℕ → List S
  | 0 => []
  | n+1 => line p :: span line r (p+stride r) n

private theorem span_snoc {S : Type} (line : ℤ → S) (r : Bool) (p : ℤ) (n : ℕ) :
    span line r p (n+1) = span line r p n ++ [line (p+stride r*(n:ℤ))] := by
  induction n generalizing p with
  | zero => simp [span]
  | succ n ih =>
    change line p :: _ = line p :: _
    rw [ih (p+stride r)]
    congr 4
    push_cast
    ring

private theorem reverse_span {S : Type} (line : ℤ → S) (r : Bool) (p : ℤ) (n : ℕ) :
    (span line r p n).reverse = span line (!r) (p+stride r*((n:ℤ)-1)) n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [span, List.reverse_cons, ih, span_snoc]
    congr 2
    · push_cast
      ring
    · simp only [flip_stride]
      push_cast
      ring_nf

private theorem sweep_span {S : Type} (rule : Rule S) (line : ℤ → S) (r : Bool) (p : ℤ) (n : ℕ) :
    (sweep (oriented rule r) (span line r p (n+2))).1 =
      span (tickLine rule line) r (p+stride r) n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change oriented rule r (line p) (line (p+stride r)) (line (p+stride r+stride r)) ::
      (sweep (oriented rule r) (span line r (p+stride r) (n+2))).1 =
      tickLine rule line (p+stride r) :: _
    rw [ih]
    congr 1
    cases r <;> simp [oriented, stride, tickLine]
    congr 2

/-- The finite cone at a given center and depth, in either scan direction. -/
def window {S : Type} (line : ℤ → S) (i : ℤ) (r : Bool) (t : ℕ) :=
  span line r (i-stride r*(t:ℤ)) (2*t+1)

private theorem flip_window {S : Type} (rule : Rule S) (line : ℤ → S) (i : ℤ) (r : Bool) (t : ℕ) :
    (sweep (oriented rule r) (window line i r (t+1))).1.reverse =
      window (tickLine rule line) i (!r) t := by
  unfold window
  rw [show 2*(t+1)+1 = (2*t+1)+2 by omega, sweep_span, reverse_span, flip_stride]
  congr 1
  push_cast
  ring

@[simp] private theorem span_length {S : Type} (line : ℤ → S) (r : Bool) (p : ℤ) (n : ℕ) :
    (span line r p n).length = n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp [span, ih]

private theorem next_cone {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (line : ℤ → S) (i : ℤ) (t : ℕ) (c : (machine e rule read).Config) (r : Bool)
    (entry : Ready e rule read c r (window line i r (t+1))) :
    Ready e rule read ((machine e rule read).run c (2*(t+1)+2))
      (!r) (window (tickLine rule line) i (!r) t) := by
  have len : (window line i r (t+1)).length = 2*(t+1)+1 := by simp [window]
  obtain ⟨l,m,xs,hr⟩ : ∃ l m xs, window line i r (t+1) = l::m::xs := by
    cases hw : window line i r (t+1) with
    | nil => rw [hw] at len; simp at len
    | cons l tail =>
      cases tail with
      | nil => rw [hw] at len; simp at len
      | cons m xs => exact ⟨l,m,xs,rfl⟩
  have pass := (sweep_once e rule read c r l m xs (hr ▸ entry)).2
  rw [← hr, len, flip_window] at pass
  exact pass

/-- Total transitions from a prepared cone, including the last delimiter read. -/
def steps (t : ℕ) := (t+1)*(t+2)

/-- One fixed machine carries out all passes and first halts at the displayed deadline. -/
theorem read_cone {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (line : ℤ → S) (i : ℤ) (t : ℕ) (c : (machine e rule read).Config) (r : Bool)
    (entry : Ready e rule read c r (window line i r t)) :
    (∃ q, ((machine e rule read).run c (steps t - 1)).control = .live q) ∧
      ((machine e rule read).run c (steps t)).control = .halt (read (evolve rule line t i)) := by
  induction t generalizing line c r with
  | zero =>
    have base : Ready e rule read c r [line i] := by simpa [window, span] using entry
    exact singleton_row e rule read c r (line i) base
  | succ t ih =>
    let n := 2*(t+1)+2
    have next := next_cone e rule read line i t c r entry
    have finish := ih (tickLine rule line) ((machine e rule read).run c n) (!r) next
    have clock : steps (t+1) = n+steps t := by unfold steps n; ring
    have positive : 0 < steps t := Nat.mul_pos (by omega) (by omega)
    have before : steps (t+1)-1 = n+(steps t-1) := by omega
    rw [before, clock, run_add _ c n (steps t-1), run_add _ c n (steps t), ← evolve_after_tick]
    exact finish

theorem no_early_halt {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (line : ℤ → S) (i : ℤ) (t : ℕ) (c : (machine e rule read).Config) (r : Bool)
    (entry : Ready e rule read c r (window line i r t)) (u : ℕ) (early : u < steps t) (b : Bool) :
    ((machine e rule read).run c u).control ≠ .halt b := by
  intro halts
  obtain ⟨q, live⟩ := (read_cone e rule read line i t c r entry).1
  have impossible := (machine e rule read).halt_persists c (show u ≤ steps t-1 by omega) halts
  rw [live] at impossible
  contradiction

/-- Prepare encoded symbols and one delimiter, preserving the rest of the supplied tape. -/
def writeRow {S : Type} (e : S ≃ Fin k) (a : Tape k) (r : Bool) (p : ℤ) : List S → Tape k
  | [] => Function.update a p (.inl .delimiter)
  | x::xs => Function.update (writeRow e a r (p+stride r) xs) p (.inr (e x))

theorem written_row {S : Type} (e : S ≃ Fin k) (a : Tape k) (r : Bool) (p : ℤ) (xs : List S) :
    RowAt e (writeRow e a r p xs) r p xs := by
  induction xs generalizing p with
  | nil => exact Function.update_self ..
  | cons x xs ih =>
    refine ⟨Function.update_self .., ?_⟩
    exact row_update_behind e r _ p _ xs (by cases r <;> simp [stride]) (ih _)

/-- A supplied work row and the machine's ordinary start state. -/
def initialRow {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool) (xs : List S) :
    (machine e rule read).Config :=
  ⟨0, .live 0, writeRow e (fun _ => .inl .blank) true 0 xs⟩

theorem initialRow_ready {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool) (xs : List S) :
    Ready e rule read (initialRow e rule read xs) true xs :=
  ⟨rfl, written_row ..⟩

theorem window_right {S : Type} (line : ℤ → S) (i : ℤ) (t : ℕ) :
    window line i true t = segment line (i-(t:ℤ)) (2*t+1) := by
  have east (p : ℤ) (n : ℕ) : span line true p n = segment line p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [span, segment, stride, ih]
  simp [window, stride, east]

/-- The observer of any local device is simulated on an actual tape from its prepared input cone. -/
theorem prepared_device (D : LocalDevice) (e : D.State ≃ Fin k) (x : Word) (t : ℕ) :
    let M := machine e D.tick D.read
    let row := segment (D.start x) (-(t:ℤ)) (2*t+1)
    (M.run (initialRow e D.tick D.read row) (steps t)).control = .halt (D.output x t) := by
  let row := window (D.start x) 0 true t
  have checked := (read_cone e D.tick D.read (D.start x) 0 t (initialRow e D.tick D.read row) true
    (initialRow_ready e D.tick D.read row)).2
  simpa [row, window_right, LocalDevice.output] using checked


private def tagBit {S : Type} (e : S ≃ Fin k) (load : Bool → S) : Symbol k → Symbol k
  | .inl (.bit b) => .inr (e (load b))
  | s => s

/-- The same finite machine can read a cone supplied as an ordinary binary input.
On its initial pass each raw bit selects a local state. -/
def binaryMachine {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool) (load : Bool → S) :
    Machine where
  workSymbols := k
  extraStates := alphabet k
  transition q symbol := (machine e rule read).transition q (tagBit e load symbol)

private def interpret {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool) (load : Bool → S)
    (c : (binaryMachine e rule read load).Config) : (machine e rule read).Config :=
  ⟨c.pos,c.control,tagBit e load ∘ c.tape⟩

private theorem written_tag {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (load : Bool → S) (q : Fin (alphabet k+1)) (s : Symbol k) :
    let a := (machine e rule read).transition q (tagBit e load s)
    tagBit e load a.write = a.write := by
  rcases h : decode e q with ⟨r,m⟩
  simp only [machine, h]
  cases s with
  | inl mark => cases mark <;> rcases m with _ | (z | ⟨l,m⟩) <;> rfl
  | inr z => rcases m with _ | (u | ⟨l,m⟩) <;> rfl

private theorem interpret_step {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (load : Bool → S) (c : (binaryMachine e rule read load).Config) :
    interpret e rule read load ((binaryMachine e rule read load).step c) =
      (machine e rule read).step (interpret e rule read load c) := by
  rcases c with ⟨p,q,tape⟩
  cases q with
  | halt b => simp [interpret, Machine.step, Machine.action, Function.comp_def]
  | live q =>
    let a := (machine e rule read).transition q (tagBit e load (tape p))
    change (⟨p+a.move.offset,a.control,tagBit e load ∘ Function.update tape p a.write⟩ :
      (machine e rule read).Config) = ⟨_,_,Function.update (tagBit e load ∘ tape) p a.write⟩
    congr 1
    funext i
    by_cases hi : i = p
    · subst i
      simpa [Function.comp_def] using written_tag e rule read load q (tape p)
    · simp [Function.comp_def, Function.update_of_ne hi]

private theorem interpret_run {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (load : Bool → S) (c : (binaryMachine e rule read load).Config) (t : ℕ) :
    interpret e rule read load ((binaryMachine e rule read load).run c t) =
      (machine e rule read).run (interpret e rule read load c) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Machine.run, interpret_step, ih, Machine.run]

private theorem east_row {S : Type} (e : S ≃ Fin k) (tape : Tape k) (p : ℤ) (cells : List S)
    (inside : ∀ j (h : j < cells.length), tape (p+(j:ℤ)) = .inr (e cells[j]))
    (edge : tape (p+cells.length) = .inl .delimiter) : RowAt e tape true p cells := by
  induction cells generalizing p with
  | nil => simpa [RowAt] using edge
  | cons z zs ih =>
    refine ⟨by simpa using inside 0 (by simp), ?_⟩
    apply ih
    · intro j hj
      simpa [stride, add_assoc, add_left_comm, add_comm] using inside (j+1) (by simpa using hj)
    · simpa [stride, add_assoc, add_left_comm, add_comm] using edge

private theorem raw_ready {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (load : Bool → S) (x : Word) :
    Ready e rule read (interpret e rule read load ((binaryMachine e rule read load).initial x []))
      true (x.map load) := by
  refine ⟨rfl, east_row e _ 0 _ ?_ ?_⟩
  · intro j hj
    have bound : j < (x.map Mark.bit).length := by simpa using hj
    simp [interpret, Machine.initial, layout, Function.comp_def, tagBit, not_lt_of_ge (Int.natCast_nonneg j),
      List.getElem?_append_left bound, List.getElem?_eq_getElem bound]
    rfl
  · simp [interpret, Machine.initial, layout, Function.comp_def, tagBit, not_lt_of_ge (Int.natCast_nonneg x.length),
      List.getElem?_append_right (show (x.map Mark.bit).length ≤ x.length by simp)]

/-- If the raw word supplies the entire binary-coded cone, the ordinary input layout suffices. -/
theorem binary_cone {S : Type} (e : S ≃ Fin k) (rule : Rule S) (read : S → Bool)
    (load : Bool → S) (x : Word) (line : ℤ → S) (i : ℤ) (t : ℕ)
    (contents : x.map load = segment line (i-(t:ℤ)) (2*t+1)) :
    let M := binaryMachine e rule read load
    (M.run (M.initial x []) (steps t)).control = .halt (read (evolve rule line t i)) := by
  have ready := raw_ready e rule read load x
  rw [contents, ← window_right] at ready
  have answer := (read_cone e rule read line i t _ true ready).2
  rw [← interpret_run] at answer
  exact answer

end PhysicalPnp.TapeSweep
