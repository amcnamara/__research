import PhysicalPnp.Locality
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# A fixed observer can receive the answer of every polynomial-time tape machine

The tape symbol and optional head form one track. A second, initially dark track
relays an accepting signal one cell per tick. A rejecting run keeps it dark.
Both tracks are updated by the same finite local rule at every site and time.
-/

namespace PhysicalPnp
namespace Machine

abbrev Cell (M : Machine) := Symbol M.workSymbols × Option (Control M.extraStates)

def encode (M : Machine) (c : M.Config) (i : ℤ) : M.Cell :=
  (c.tape i, if c.pos = i then some c.control else none)

def writeSymbol (M : Machine) (cell : M.Cell) : Symbol M.workSymbols :=
  match cell.2 with
  | none => cell.1
  | some q => (M.action q cell.1).write

def sendHead (M : Machine) (cell : M.Cell) (d : Direction) : Option (Control M.extraStates) :=
  match cell.2 with
  | none => none
  | some q =>
    let a := M.action q cell.1
    if a.move = d then some a.control else none

def tapeRule (M : Machine) (l m r : M.Cell) : M.Cell :=
  (M.writeSymbol m, (M.sendHead l .right).or ((M.sendHead m .stay).or (M.sendHead r .left)))

theorem send_encoded (M : Machine) (c : M.Config) (i : ℤ) (d : Direction) :
    M.sendHead (M.encode c i) d =
      if c.pos = i ∧ (M.action c.control (c.tape c.pos)).move = d then
        some (M.action c.control (c.tape c.pos)).control else none := by
  by_cases h : c.pos = i
  · subst i
    simp [encode, sendHead]
  · simp [encode, sendHead, h]

theorem write_encoded (M : Machine) (c : M.Config) (i : ℤ) :
    M.writeSymbol (M.encode c i) = (M.step c).tape i := by
  by_cases h : c.pos = i
  · subst i
    simp [step, encode, writeSymbol]
  · simp [step, encode, writeSymbol, h, Function.update_of_ne (Ne.symm h)]

/-- On valid one-head configurations the three-cell rule performs one tape step. -/
theorem tapeRule_encodes_step (M : Machine) (c : M.Config) :
    tickLine M.tapeRule (M.encode c) = M.encode (M.step c) := by
  funext i
  apply Prod.ext
  · exact M.write_encoded c i
  · change ((M.sendHead _ .right).or ((M.sendHead _ .stay).or (M.sendHead _ .left))) = _
    simp only [send_encoded]
    simp only [encode, step]
    generalize M.action c.control (c.tape c.pos) = a
    cases h : a.move <;>
      simp [Direction.offset, h, show c.pos = i - 1 ↔ c.pos + 1 = i by omega,
        show c.pos = i + 1 ↔ c.pos + -1 = i by omega]

def emits (M : Machine) (cell : M.Cell) : Bool :=
  decide (cell.2 = some (.halt true))

theorem emits_encoded (M : Machine) (c : M.Config) (i : ℤ) :
    M.emits (M.encode c i) = decide (c.pos = i ∧ c.control = .halt true) := by
  by_cases h : c.pos = i <;> simp [emits, encode, h]

abbrev Site (M : Machine) := M.Cell × Bool

def signalRule (M : Machine) (l m r : M.Site) : M.Site :=
  (M.tapeRule l.1 m.1 r.1, l.2 || m.2 || r.2 || M.emits m.1)

def network (M : Machine) (c : M.Config) (t : ℕ) : ℤ → M.Site :=
  evolve M.signalRule (fun i => (M.encode c i, false)) t

theorem network_simulates (M : Machine) (c : M.Config) (t : ℕ) (i : ℤ) :
    (M.network c t i).1 = M.encode (M.run c t) i := by
  induction t generalizing i with
  | zero => rfl
  | succ t ih =>
    change M.tapeRule (M.network c t (i-1)).1 (M.network c t i).1 (M.network c t (i+1)).1 = _
    rw [ih, ih, ih]
    exact congrFun (M.tapeRule_encodes_step (M.run c t)) i

theorem signal_step (M : Machine) (c : M.Config) (t : ℕ) (i : ℤ) :
    (M.network c (t+1) i).2 =
      ((M.network c t (i-1)).2 || (M.network c t i).2 || (M.network c t (i+1)).2 ||
        M.emits (M.encode (M.run c t) i)) := by
  rw [← M.network_simulates c t i]
  rfl

theorem reject_stays_dark (M : Machine) (c : M.Config) {u : ℕ}
    (reject : (M.run c u).control = .halt false) (t : ℕ) (i : ℤ) :
    (M.network c t i).2 = false := by
  have never (k : ℕ) : (M.run c k).control ≠ .halt true := by
    intro yes
    exact Bool.noConfusion (M.halt_unique c reject yes)
  induction t generalizing i with
  | zero => rfl
  | succ t ih => simp [signal_step, ih, emits_encoded, never]

/-- An accepting pulse reaches every site at distance at most k after k extra ticks. -/
theorem signal_spreads (M : Machine) (c : M.Config) {s : ℕ} {j : ℤ}
    (lit : (M.network c s j).2 = true) (k : ℕ) (i : ℤ)
    (lo : j - (k : ℤ) ≤ i) (hi : i ≤ j + k) : (M.network c (s + k) i).2 = true := by
  induction k generalizing i with
  | zero =>
    have h : i = j := by omega
    simpa [h] using lit
  | succ k ih =>
    rw [Nat.add_succ, signal_step]
    rcases lt_trichotomy i j with h | h | h
    · simp [ih (i + 1) (by omega) (by omega)]
    · simp [ih i (by omega) (by omega)]
    · simp [ih (i - 1) (by omega) (by omega)]

/-- A result produced anywhere on the tape by time t is observable at site zero at 2t+1. -/
theorem origin_output (M : Machine) (x w : Word) (t : ℕ) (b : Bool)
    (result : (M.run (M.initial x w) t).control = .halt b) :
    (M.network (M.initial x w) (t + t + 1) 0).2 = b := by
  let c := M.initial x w
  cases b with
  | false => exact M.reject_stays_dark c result _ _
  | true =>
    have lit : (M.network c (t+1) (M.run c t).pos).2 = true := by
      rw [signal_step, emits_encoded]
      simp [c, result]
    have bounds := M.head_range c t
    have base : c.pos = 0 := rfl
    have h := M.signal_spreads c lit t 0 (by omega) (by omega)
    simpa [Nat.add_right_comm] using h

def device (M : Machine) : LocalDevice where
  State := M.Site
  load origin mark := ((.inl mark, if origin then some (.live 0) else none), false)
  tick := M.signalRule
  read := Prod.snd
  quiescent := rfl

theorem device_start (M : Machine) (x : Word) :
    M.device.start x = fun i => (M.encode (M.initial x []) i, false) := by
  funext i
  simp [LocalDevice.start, device, initial, encode, eq_comm]

end Machine

/-- The same uniform finite local device works for every length, with polynomial slowdown
including transmission of the decision to a fixed output cell. -/
theorem p_subset_localP {L : Language} (h : InP L) : InLocalP L := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨M.device, p + p + 1, fun x => ?_⟩
  simp only [LocalDevice.output, M.device_start, Polynomial.eval_add, Polynomial.eval_one]
  exact M.origin_output x [] _ _ (hM x)

/-- A fixed NP language must defeat every finite local device and every polynomial
deadline on some ordinary binary input for this route to separate the classes. -/
theorem local_lower_bound_separates (L : Language) (hNP : InNP L)
    (lower : ∀ (D : LocalDevice) (p : Polynomial ℕ), ∃ x : Word,
      D.output x (p.eval x.length) ≠ L x) : ¬ PEqualsNP := by
  intro same
  obtain ⟨D, p, correct⟩ := p_subset_localP ((same L).mpr hNP)
  obtain ⟨x, hx⟩ := lower D p
  exact hx (correct x)

/-- In the other direction, a local algorithm for each NP language and a polynomial
classical implementation of each such clocked readout would establish equality. -/
theorem local_upper_bound_collapses
    (algorithms : ∀ L : Language, InNP L → InLocalP L)
    (compile : ∀ (D : LocalDevice) (p : Polynomial ℕ),
      InP (fun x => D.output x (p.eval x.length))) : PEqualsNP := by
  intro L
  refine ⟨p_subset_np, fun hNP => ?_⟩
  obtain ⟨D, p, correct⟩ := algorithms L hNP
  exact (funext correct) ▸ compile D p

end PhysicalPnp
