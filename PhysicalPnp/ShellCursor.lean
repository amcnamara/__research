import PhysicalPnp.ConeLoaderTable
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! A finite program with a fixed number of address cursors on one mutable array.
Each operation reads the original input mark and one work cell at the selected
cursor. Moving a cursor costs one instruction per square. The native compiler
in ShellCursorNative charges the physical tape head for finding each cursor. -/

namespace PhysicalPnp.ShellCursor

structure Bank (R A : Type) where
  pos : R → ℕ
  mem : ℕ → A

structure View (R A : Type) where
  raw : Mark
  work : A
  zero : Bool
  here : R → Bool

structure Action (Q A : Type) where
  write : A
  move : Direction
  next : Q ⊕ Bool

structure Program (R A Q : Type) where
  start : Q
  blank : A
  select : Q → R
  act : Q → View R A → Action Q A

def initial (P : Program R A Q) : Bank R A :=
  ⟨fun _ => 0, fun _ => P.blank⟩

def advance : Direction → ℕ → ℕ
  | .left, i => i - 1
  | .stay, i => i
  | .right, i => i + 1

def view (x w : Word) (b : Bank R A) (r : R) : View R A :=
  ⟨layout x w (b.pos r), b.mem (b.pos r), decide (b.pos r = 0),
    fun s => decide (b.pos r = b.pos s)⟩

def store [DecidableEq R] (b : Bank R A) (r : R) (a : Action Q A) : Bank R A :=
  ⟨Function.update b.pos r (advance a.move (b.pos r)),
    Function.update b.mem (b.pos r) a.write⟩

def step [DecidableEq R] (P : Program R A Q) (x w : Word) (q : Q) (b : Bank R A) :
    (Q ⊕ Bool) × Bank R A :=
  let r := P.select q
  let a := P.act q (view x w b r)
  (a.next, store b r a)

inductive Path [DecidableEq R] (P : Program R A Q) (x w : Word) :
    (Q ⊕ Bool) → Bank R A → ℕ → (Q ⊕ Bool) → Bank R A → Prop
  | nil (k b) : Path P x w k b 0 k b
  | step {q b t k c} :
    Path P x w (ShellCursor.step P x w q b).1 (ShellCursor.step P x w q b).2 t k c →
    Path P x w (.inl q) b (t + 1) k c

theorem Path.join [DecidableEq R] {P : Program R A Q} {x w : Word} {k l m : Q ⊕ Bool}
    {a b c : Bank R A} {s t : ℕ} (first : Path P x w k a s l b)
    (later : Path P x w l b t m c) : Path P x w k a (s + t) m c := by
  induction first with
  | nil => simpa using later
  | step h ih => simpa only [Nat.succ_add] using Path.step (ih later)

theorem advance_bound (d : Direction) (i : ℕ) : advance d i ≤ i+1 := by
  cases d <;> simp [advance]
  omega

theorem store_bound [DecidableEq R] (b : Bank R A) (r : R) (a : Action Q A)
    {h : ℕ} (bound : ∀ s, b.pos s ≤ h) (s : R) : (store b r a).pos s ≤ h+1 := by
  by_cases eq : s = r
  · subst s
    exact (by simpa [store] using
      (advance_bound a.move (b.pos r)).trans (Nat.succ_le_succ (bound r)))
  · simpa [store, Function.update_of_ne eq] using (bound s).trans (Nat.le_succ h)

end PhysicalPnp.ShellCursor
