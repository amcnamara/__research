import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.DeriveFintype

/-!
# Uniform decision and verification

One deterministic head moves at most one square on a two-sided tape per step.
A finite table may inspect only the head state and the symbol under the head.
Both decision and verification use the same layout, input | certificate.
An empty certificate costs one delimiter. Halting states are absorbing.
-/

namespace PhysicalPnp

abbrev Word := List Bool
abbrev Language := Word → Bool

inductive Mark where
  | blank
  | bit (value : Bool)
  | delimiter
  deriving DecidableEq, Fintype

/-- Positions start at zero. All squares outside the input are blank. -/
def layout (x certificate : Word) (i : ℤ) : Mark :=
  if i < 0 then .blank else
    ((x.map Mark.bit ++ [.delimiter] ++ certificate.map Mark.bit)[i.toNat]?).getD .blank

inductive Direction where
  | left | stay | right
  deriving DecidableEq

def Direction.offset : Direction → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

inductive Control (q : ℕ) where
  | live (state : Fin (q + 1))
  | halt (answer : Bool)
  deriving DecidableEq, Fintype

abbrev Symbol (a : ℕ) := Mark ⊕ Fin a

structure Action (q a : ℕ) where
  move : Direction
  control : Control q
  write : Symbol a

structure Machine where
  extraStates : ℕ
  workSymbols : ℕ
  transition : Fin (extraStates + 1) → Symbol workSymbols → Action extraStates workSymbols

namespace Machine

structure Config (M : Machine) where
  pos : ℤ
  control : Control M.extraStates
  tape : ℤ → Symbol M.workSymbols

def initial (M : Machine) (x w : Word) : M.Config :=
  ⟨0, .live 0, fun i => .inl (layout x w i)⟩

def action (M : Machine) (q : Control M.extraStates) (s : Symbol M.workSymbols) :
    Action M.extraStates M.workSymbols :=
  match q with
  | .live state => M.transition state s
  | .halt b => ⟨.stay, .halt b, s⟩

def step (M : Machine) (c : M.Config) : M.Config :=
  let a := M.action c.control (c.tape c.pos)
  ⟨c.pos + a.move.offset, a.control, Function.update c.tape c.pos a.write⟩

def run (M : Machine) (c : M.Config) : ℕ → M.Config
  | 0 => c
  | t + 1 => M.step (M.run c t)

theorem halt_persists (M : Machine) (c : M.Config) {t u : ℕ} {b : Bool}
    (htu : t ≤ u) (h : (M.run c t).control = .halt b) :
    (M.run c u).control = .halt b := by
  induction u, htu using Nat.le_induction with
  | base => exact h
  | succ u _ ih => simp [run, step, ih, action]

theorem halt_unique (M : Machine) (c : M.Config) {t u : ℕ} {a b : Bool}
    (ht : (M.run c t).control = .halt a) (hu : (M.run c u).control = .halt b) : a = b := by
  rcases le_total t u with h | h
  · exact Control.halt.inj ((M.halt_persists c h ht).symm.trans hu)
  · exact Control.halt.inj (ht.symm.trans (M.halt_persists c h hu))

theorem head_range (M : Machine) (c : M.Config) (t : ℕ) :
    c.pos - (t : ℤ) ≤ (M.run c t).pos ∧ (M.run c t).pos ≤ c.pos + (t : ℤ) := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    let d := (M.action (M.run c t).control ((M.run c t).tape (M.run c t).pos)).move
    change _ ≤ (M.run c t).pos + d.offset ∧ (M.run c t).pos + d.offset ≤ _
    have hd : -1 ≤ d.offset ∧ d.offset ≤ 1 := by cases d <;> decide
    omega

end Machine

/-- A single finite machine and a single clock work for every input length. -/
def InP (L : Language) : Prop :=
  ∃ (M : Machine) (p : Polynomial ℕ), ∀ x : Word,
    (M.run (M.initial x []) (p.eval x.length)).control = .halt (L x)

/-- The verifier halts on every short certificate. The clock depends on the input length
because the certificate length already has a polynomial bound in that length. -/
def InNP (L : Language) : Prop :=
  ∃ (V : Machine) (s p : Polynomial ℕ),
    (∀ (x w : Word), w.length ≤ s.eval x.length →
      ∃ b, (V.run (V.initial x w) (p.eval x.length)).control = .halt b) ∧
    (∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ s.eval x.length ∧
      (V.run (V.initial x w) (p.eval x.length)).control = .halt true)

def PEqualsNP : Prop := ∀ L : Language, InP L ↔ InNP L

theorem p_subset_np {L : Language} (h : InP L) : InNP L := by
  obtain ⟨M, p, hM⟩ := h
  refine ⟨M, 0, p, ?_, ?_⟩
  · intro x w hw
    have he : w = [] := by simpa using hw
    subst w
    exact ⟨L x, hM x⟩
  · intro x
    constructor
    · intro hx
      exact ⟨[], by simp, hx ▸ hM x⟩
    · rintro ⟨w, hw, hyes⟩
      have he : w = [] := by simpa using hw
      subst w
      exact Control.halt.inj ((hM x).symm.trans hyes)

end PhysicalPnp
