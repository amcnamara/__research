import PhysicalPnp.ConeLoaderInterface
import Mathlib.Logic.Equiv.Fin.Basic

/-! Typed finite instructions compile into the project's numerical tape machine one step for one step. -/

namespace PhysicalPnp.ConeLoader

structure Instr (Q A : Type) where
  move : Direction
  next : Q ⊕ Bool
  write : A

structure Table (Q A : Type) where
  start : Q
  input : Mark → A
  act : Q → A → Instr Q A

structure Frame (Q A : Type) where
  pos : ℤ
  ctrl : Q ⊕ Bool
  tape : ℤ → A

namespace Table

variable {Q A : Type} (P : Table Q A)

def step (c : Frame Q A) : Frame Q A :=
  match c.ctrl with
  | .inr _ => c
  | .inl q =>
    let v := P.act q (c.tape c.pos)
    ⟨c.pos+v.move.offset, v.next, Function.update c.tape c.pos v.write⟩

def run (P : Table Q A) (c : Frame Q A) : ℕ → Frame Q A
  | 0 => c
  | n+1 => P.step (run P c n)

theorem run_add (c : Frame Q A) (m n : ℕ) : P.run c (m+n) = P.run (P.run c m) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg P.step ih

def initial (x : Word) : Frame Q A := ⟨0,.inl P.start, P.input ∘ layout x []⟩

def initialPair (x w : Word) : Frame Q A := ⟨0,.inl P.start,P.input ∘ layout x w⟩

private def readState (e : Q ≃ Fin q) : Fin (q+1) → Q := Fin.cases P.start e.symm

/-- Test the start tag directly. The other tags can be large even when
the guest has executed a single transition. -/
private def directState (e : Q ≃ Fin q) : Fin (q+1) → Q
  | ⟨0,_⟩ => P.start
  | ⟨j+1,h⟩ => e.symm ⟨j,Nat.lt_of_succ_lt_succ h⟩

@[csimp] private theorem readState_direct : @readState = @directState := by
  funext Q A P q e i
  exact Fin.cases rfl (fun _=>rfl) i

private def readControl (e : Q ≃ Fin q) : Control q → Q ⊕ Bool
  | .live i => .inl (P.readState e i)
  | .halt b => .inr b

private def writeControl (e : Q ≃ Fin q) : Q ⊕ Bool → Control q
  | .inl s => .live (e s).succ
  | .inr b => .halt b

private def readSymbol (e : A ≃ Fin a) : Symbol a → A := Sum.elim P.input e.symm

/-- Numbered finite control, with the native state zero as its start. -/
def machine (qc : Q ≃ Fin q) (ac : A ≃ Fin a) : Machine where
  extraStates := q
  workSymbols := a
  transition i symbol :=
    let v := P.act (P.readState qc i) (P.readSymbol ac symbol)
    ⟨v.move, writeControl qc v.next, .inr (ac v.write)⟩

def view (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (c : (P.machine qc ac).Config) : Frame Q A :=
  ⟨c.pos, P.readControl qc c.control, P.readSymbol ac ∘ c.tape⟩

theorem view_step (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (c : (P.machine qc ac).Config) :
    P.view qc ac ((P.machine qc ac).step c) = P.step (P.view qc ac c) := by
  rcases c with ⟨p, q₀, tape⟩
  cases q₀ with
  | halt b => simp [view, Machine.step, Machine.action, step, readControl, Direction.offset]
  | live i =>
    let v := P.act (P.readState qc i) (P.readSymbol ac (tape p))
    change (⟨p+v.move.offset,P.readControl qc (writeControl qc v.next),
      P.readSymbol ac ∘ Function.update tape p (.inr (ac v.write))⟩ : Frame Q A) =
      ⟨p+v.move.offset,v.next,Function.update (P.readSymbol ac ∘ tape) p v.write⟩
    congr 1
    · cases v.next <;> simp [readControl, writeControl, readState]
    · funext j
      by_cases h : j = p
      · subst j; simp [Function.comp_def, readSymbol]
      · simp [Function.comp_def, Function.update_of_ne h]

theorem view_run (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (c : (P.machine qc ac).Config) (n : ℕ) :
    P.view qc ac ((P.machine qc ac).run c n) = P.run (P.view qc ac c) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Machine.run, view_step, ih, run]

theorem view_initial (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (x : Word) :
    P.view qc ac ((P.machine qc ac).initial x []) = P.initial x := rfl

theorem view_initial_pair (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (x w : Word) :
    P.view qc ac ((P.machine qc ac).initial x w) = P.initialPair x w := rfl

theorem machine_pos_pair (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (x w : Word) (n : ℕ) :
    ((P.machine qc ac).run ((P.machine qc ac).initial x w) n).pos = (P.run (P.initialPair x w) n).pos := by
  rw [← P.view_initial_pair qc ac x w, ← P.view_run]; rfl

theorem machine_pos (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (x : Word) (n : ℕ) :
    ((P.machine qc ac).run ((P.machine qc ac).initial x []) n).pos = (P.run (P.initial x) n).pos :=
  P.machine_pos_pair qc ac x [] n

theorem machine_halts_pair (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (x w : Word) (n : ℕ) (b : Bool)
    (h : (P.run (P.initialPair x w) n).ctrl = .inr b) :
    ((P.machine qc ac).run ((P.machine qc ac).initial x w) n).control = .halt b := by
  rw [← P.view_initial_pair qc ac x w, ← P.view_run] at h
  change P.readControl qc _ = .inr b at h
  cases hc : ((P.machine qc ac).run ((P.machine qc ac).initial x w) n).control with
  | live i => rw [hc] at h; contradiction
  | halt a => rw [hc] at h; exact congrArg Control.halt (Sum.inr.inj h)

theorem machine_halts (qc : Q ≃ Fin q) (ac : A ≃ Fin a) (x : Word) (n : ℕ) (b : Bool)
    (h : (P.run (P.initial x) n).ctrl = .inr b) :
    ((P.machine qc ac).run ((P.machine qc ac).initial x []) n).control = .halt b :=
  P.machine_halts_pair qc ac x [] n b h

end Table

def markIndex : Mark ≃ Fin 4 :=
  let tags : Mark ≃ Bool ⊕ Bool :=
    ⟨fun | .blank => .inl false | .delimiter => .inl true | .bit b => .inr b,
     fun | .inl false => .blank | .inl true => .delimiter | .inr b => .bit b,
     fun m => by cases m <;> rfl, fun s => by rcases s with (_ | _) <;> rename_i b <;> cases b <;> rfl⟩
  tags.trans ((finTwoEquiv.symm.sumCongr finTwoEquiv.symm).trans finSumFinEquiv)

def symbolIndex (a : ℕ) : Symbol a ≃ Fin (4+a) :=
  (markIndex.sumCongr (Equiv.refl (Fin a))).trans finSumFinEquiv

end PhysicalPnp.ConeLoader
