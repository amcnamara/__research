import PhysicalPnp.Machine
import Mathlib.Tactic.Ring

/-!
# A finite observer in a scalable local system

Each cell sees only itself and its two immediate neighbors. The finite window
evaluator counts calls to the local rule, including calls on blank cells.
-/

namespace PhysicalPnp

abbrev Rule (S : Type) := S → S → S → S

def tickLine {S : Type} (rule : Rule S) (row : ℤ → S) (i : ℤ) : S :=
  rule (row (i - 1)) (row i) (row (i + 1))

def evolve {S : Type} (rule : Rule S) (row : ℤ → S) : ℕ → ℤ → S
  | 0 => row
  | t + 1 => tickLine rule (evolve rule row t)

theorem evolve_after_tick {S : Type} (rule : Rule S) (row : ℤ → S) (t : ℕ) :
    evolve rule (tickLine rule row) t = evolve rule row (t + 1) := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (tickLine rule) ih

/-- Inputs agreeing on the past light cone give the same observation. -/
theorem causal_cone {S : Type} (rule : Rule S) (u v : ℤ → S) (t : ℕ) (i : ℤ)
    (h : ∀ j, i - (t : ℤ) ≤ j → j ≤ i + t → u j = v j) :
    evolve rule u t i = evolve rule v t i := by
  induction t generalizing i with
  | zero => exact h i (by simp) (by simp)
  | succ t ih =>
    have atSite (j : ℤ) (lo : i - 1 ≤ j) (hi : j ≤ i + 1) :
        evolve rule u t j = evolve rule v t j :=
      ih j fun k h₁ h₂ => h k (by omega) (by omega)
    unfold evolve tickLine
    rw [atSite (i-1) (by omega) (by omega), atSite i (by omega) (by omega),
      atSite (i+1) (by omega) (by omega)]

/-- A finite row of consecutive cells, from left to right. -/
def segment {S : Type} (row : ℤ → S) : ℤ → ℕ → List S
  | _, 0 => []
  | i, n + 1 => row i :: segment row (i + 1) n

/-- Sweep all triples in a row once. The second component counts rule applications. -/
def sweep {S : Type} (rule : Rule S) : List S → List S × ℕ
  | a :: b :: c :: xs =>
    let (tail, calls) := sweep rule (b :: c :: xs)
    (rule a b c :: tail, calls + 1)
  | _ => ([], 0)

theorem sweep_segment {S : Type} (rule : Rule S) (row : ℤ → S) (i : ℤ) (n : ℕ) :
    sweep rule (segment row i (n + 2)) = (segment (tickLine rule row) (i + 1) n, n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (let (tail, calls) := sweep rule (segment row (i + 1) (n + 2))
            (rule (row i) (row (i + 1)) (row (i + 1 + 1)) :: tail, calls + 1)) = _
    rw [ih]
    simp [segment, tickLine]

/-- Discard the two outside cells on each sweep. -/
def contract {S : Type} (rule : Rule S) : ℕ → List S → List S × ℕ
  | 0, row => (row, 0)
  | t + 1, row =>
    let (next, here) := sweep rule row
    let (final, later) := contract rule t next
    (final, here + later)

/-- Exact work to read one cell after t ticks from a window of 2t+1 initial cells. -/
theorem contract_cone {S : Type} (rule : Rule S) (row : ℤ → S) (t : ℕ) (i : ℤ) :
    contract rule t (segment row (i - t) (2 * t + 1)) =
      ([evolve rule row t i], t ^ 2) := by
  induction t generalizing row with
  | zero => simp [segment, evolve, contract]
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by omega, contract, sweep_segment]
    simp only [Int.natCast_succ, show i - ((t : ℤ) + 1) + 1 = i - t by omega]
    rw [ih, evolve_after_tick]
    congr 1
    ring

/-- A single homogeneous law and a local, origin-marked input loader for every length.
The blank background is a fixed point of the law. -/
structure LocalDevice where
  State : Type
  [finiteState : Fintype State]
  load : Bool → Mark → State
  tick : Rule State
  read : State → Bool
  quiescent : tick (load false .blank) (load false .blank) (load false .blank) =
    load false .blank

def LocalDevice.start (D : LocalDevice) (x : Word) : ℤ → D.State :=
  fun i => D.load (decide (i = 0)) (layout x [] i)

def LocalDevice.output (D : LocalDevice) (x : Word) (t : ℕ) : Bool :=
  D.read (evolve D.tick (D.start x) t 0)

def InLocalP (L : Language) : Prop :=
  ∃ (D : LocalDevice) (p : Polynomial ℕ), ∀ x : Word, D.output x (p.eval x.length) = L x

end PhysicalPnp
