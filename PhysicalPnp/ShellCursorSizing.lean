import PhysicalPnp.ShellCursorNative
import PhysicalPnp.UnaryClock

/-! Manufacture a side length or a round count from the single public input.
A fixed finite prefix adds a prescribed polynomial in the distance to the
delimiter to one application cursor. All scratch cells and other application
cursors survive, including when the raw tape also contains a certificate. -/

namespace PhysicalPnp.ShellCursor.Sizing

open ClockProgram (Op Script)
open private layout_delimiter from PhysicalPnp.UnaryClock

inductive Mode (I K Q : Type)
  | count (q : K)
  | reset (i : I) (k : Option K)
  | body (q : Q)
  deriving Fintype

private def label (start : Q) : Option K → Mode I K Q
  | some k => .count k
  | none => .body start

private def within : Q ⊕ Bool → Mode I K Q ⊕ Bool
  | .inl q => .inl (.body q)
  | .inr b => .inr b

private def projectView (v : View (I ⊕ R) A) : View R A :=
  ⟨v.raw, v.work, v.zero, fun r => v.here (.inr r)⟩

def prefixProgram (code : K → Op I (Option K)) (entry : Option K)
    (dst : R) (P : Program R A Q) : Program (I ⊕ R) A (Mode I K Q) where
  start := label P.start entry
  blank := P.blank
  select
    | .count q => match code q with | .emit _ => .inr dst | .count i _ _ => .inl i
    | .reset i _ => .inl i
    | .body q => .inr (P.select q)
  act
    | .count q, v => match code q with
      | .emit k => ⟨v.work, .right, .inl (label P.start k)⟩
      | .count i k last =>
        if v.raw = .delimiter then ⟨v.work, .stay, .inl (.reset i last)⟩
        else ⟨v.work, .right, .inl (label P.start k)⟩
    | .reset i k, v =>
      if v.zero then ⟨v.work, .stay, .inl (label P.start k)⟩
      else ⟨v.work, .left, .inl (.reset i k)⟩
    | .body q, v =>
      let a := P.act q (projectView v)
      ⟨a.write, a.move, within a.next⟩

def pack (locals : I → ℕ) (b : Bank R A) : Bank (I ⊕ R) A :=
  ⟨Sum.elim locals b.pos, b.mem⟩

@[simp] private theorem leftPos (ls : I → ℕ) (b : Bank R A) (i : I) :
    (pack ls b).pos (.inl i) = ls i := rfl

@[simp] private theorem rightPos (ls : I → ℕ) (b : Bank R A) (r : R) :
    (pack ls b).pos (.inr r) = b.pos r := rfl

@[simp] private theorem work (ls : I → ℕ) (b : Bank R A) : (pack ls b).mem = b.mem := rfl

private def position [DecidableEq R] (b : Bank R A) (r : R) (i : ℕ) : Bank R A :=
  {b with pos := Function.update b.pos r i}

private def paired [DecidableEq R] (dst : R) (base : Bank R A) (clock : ClockProgram.Bank I) :=
  pack clock.reg (position base dst clock.out)

private theorem local_store [DecidableEq R] [DecidableEq I] (locals : I → ℕ) (b : Bank R A)
    (i : I) (dir : Direction) (k : K ⊕ Bool) :
    store (pack locals b) (.inl i) ⟨b.mem (locals i), dir, k⟩ =
      pack (Function.update locals i (advance dir (locals i))) b := by
  unfold pack store
  simp only [Sum.elim_inl, Function.update_eq_self]
  congr 1
  funext r
  cases r <;> simp [Function.update_apply]

private theorem body_store [DecidableEq R] [DecidableEq I] (locals : I → ℕ)
    (b : Bank R A) (r : R) (a : Action Q A) (k : K ⊕ Bool) :
    store (pack locals b) (.inr r) ⟨a.write, a.move, k⟩ = pack locals (store b r a) := by
  unfold pack store
  simp only [Sum.elim_inr]
  congr 1
  funext s
  cases s <;> simp [Function.update_apply]

private theorem output_store [DecidableEq R] [DecidableEq I] (dst : R) (base : Bank R A)
    (b : ClockProgram.Bank I) (k : K ⊕ Bool) :
    store (paired dst base b) (.inr dst) ⟨base.mem b.out, .right, k⟩ =
      paired dst base {b with out := b.out+1} := by
  rw [paired, body_store b.reg (position base dst b.out) dst (⟨base.mem b.out, .right, k⟩ : Action K A) k]
  simp [paired, position, store, advance, Function.update_idem, Function.update_eq_self]

private theorem one [DecidableEq R] {P : Program R A Q} {x w : Word} {q : Q}
    {b c : Bank R A} {k : Q ⊕ Bool} (eq : step P x w q b = (k,c)) :
    Path P x w (.inl q) b 1 k c := by
  apply Path.step
  rw [eq]
  exact .nil _ _

section Compilation

variable [DecidableEq I] [DecidableEq R]
variable (code : K → Op I (Option K)) (entry : Option K) (dst : R) (P : Program R A Q)
variable (x w : Word)

private theorem rewind (i : I) (k : Option K) (n : ℕ) (ls : I → ℕ) (b : Bank R A) :
    Path (prefixProgram code entry dst P) x w (.inl (.reset i k))
      (pack (Function.update ls i n) b) (n+1) (.inl (label P.start k))
      (pack (Function.update ls i 0) b) := by
  induction n with
  | zero =>
    apply one
    simp only [step, prefixProgram, view, leftPos, work, Function.update_self, decide_true, if_true]
    apply congrArg (Prod.mk _)
    simpa [advance, Function.update_idem] using local_store (Function.update ls i 0) b i .stay
      (.inl (label P.start k) : Mode I K Q ⊕ Bool)
  | succ n ih =>
    apply Path.step
    simp only [step, prefixProgram, view, leftPos, work, Function.update_self, Nat.succ_ne_zero,
      decide_false, Bool.false_eq_true, if_false]
    have update := local_store (Function.update ls i (n+1)) b i .left
      (.inl (.reset i k) : Mode I K Q ⊕ Bool)
    simp [advance, Function.update_idem] at update
    rw [update]
    exact ih

private theorem translates (base : Bank R A) {k last : Option K} {b c : ClockProgram.Bank I}
    {t : ℕ} (path : ClockProgram.Path code x.length k b t last c) :
    ∃ u ≤ t*(x.length+2), Path (prefixProgram code entry dst P) x w (.inl (label P.start k))
      (paired dst base b) u (.inl (label P.start last)) (paired dst base c) := by
  induction path with
  | nil => exact ⟨0, by simp, .nil _ _⟩
  | @step q b t last c path ih =>
    obtain ⟨u, hu, rest⟩ := ih
    have front : ∃ v ≤ x.length+2, Path (prefixProgram code entry dst P) x w (.inl (.count q))
        (paired dst base b) v (.inl (label P.start ((code q).exec x.length b).1))
          (paired dst base ((code q).exec x.length b).2) := by
      cases op : code q with
      | emit k =>
        refine ⟨1, by omega, one ?_⟩
        simp only [step, prefixProgram, op, view, paired, pack, position, Sum.elim_inr,
          Function.update_self, Op.exec]
        exact congrArg (Prod.mk _) (output_store dst base b _)
      | count i body last =>
        by_cases endAt : b.reg i = x.length
        · have mark : layout x w (b.reg i) = .delimiter := (layout_delimiter ..).mpr (by exact_mod_cast endAt)
          have enter : Path (prefixProgram code entry dst P) x w (.inl (.count q))
              (paired dst base b) 1 (.inl (.reset i last)) (paired dst base b) := by
            apply one
            simp only [step, prefixProgram, op, view, paired, leftPos, work, mark, if_true]
            apply congrArg (Prod.mk _)
            simpa [advance, Function.update_eq_self] using
              local_store b.reg (position base dst b.out) i .stay (.inl (.reset i last) : Mode I K Q ⊕ Bool)
          have back := rewind code entry dst P x w i last (b.reg i) b.reg (position base dst b.out)
          rw [Function.update_eq_self] at back
          refine ⟨1+(b.reg i+1), by omega, ?_⟩
          simpa [Op.exec, endAt, paired] using enter.join back
        · have mark : layout x w (b.reg i) ≠ .delimiter :=
            fun h => endAt (by exact_mod_cast (layout_delimiter ..).mp h)
          refine ⟨1, by omega, one ?_⟩
          simp only [step, prefixProgram, op, view, paired, leftPos, work, mark, if_false,
            Op.exec, endAt]
          exact congrArg (Prod.mk _) (local_store b.reg (position base dst b.out) i .right
            (.inl (label P.start body) : Mode I K Q ⊕ Bool))
    obtain ⟨v, hv, oneOp⟩ := front
    exact ⟨v+u, by rw [Nat.succ_mul]; omega, oneOp.join rest⟩

/-- Once control enters the application, private loop counters are invisible
and every application instruction costs exactly one cursor operation. -/
theorem body_path (locals : I → ℕ) {a b : Bank R A} {k l : Q ⊕ Bool} {t : ℕ}
    (path : Path P x w k a t l b) :
    Path (prefixProgram code entry dst P) x w (within k) (pack locals a) t (within l) (pack locals b) := by
  induction path with
  | nil => exact .nil _ _
  | @step q b t l c path ih =>
    apply Path.step
    let a := P.act q (view x w b (P.select q))
    change Path _ _ _ (within a.next) (store (pack locals b) (.inr (P.select q))
      ⟨a.write, a.move, within a.next⟩) _ _ _
    rw [body_store locals b (P.select q) a (within a.next)]
    exact ih

end Compilation

/-- A composable prefix for a prescribed side length, stride or clock.
It samples the public delimiter directly on the raw input and adds the
computed value to the chosen cursor, even with nonempty application storage. -/
theorem prepare [DecidableEq I] [DecidableEq R] (s : Script I) (safe : s.Safe)
    (dst : R) (P : Program R A Q) (x w : Word) (base : Bank R A) :
    ∃ u ≤ s.ticks.eval x.length*(x.length+2),
      Path (prefixProgram s.code s.start dst P) x w
        (.inl (prefixProgram s.code s.start dst P).start) (pack (fun _ => 0) base)
        u (.inl (.body P.start))
        (pack (fun _ => 0) {base with
          pos := Function.update base.pos dst (base.pos dst + s.output.eval x.length)}) := by
  let b : ClockProgram.Bank I := ⟨base.pos dst, fun _ => 0⟩
  have source := s.executes safe x.length b (fun _ _ => rfl)
  have target := translates s.code s.start dst P x w base source
  simpa [b, paired, position, Function.update_eq_self, prefixProgram, label] using target

end PhysicalPnp.ShellCursor.Sizing
