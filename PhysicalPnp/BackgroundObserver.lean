import PhysicalPnp.ConeLoaderTable
import Mathlib.Tactic

/-! A finite observer serves one marked work or read-only square per instruction. -/

namespace PhysicalPnp.BackgroundAdvice

open ConeLoader

inductive Tag where
  | start | bit (b : Bool) | stop
  deriving DecidableEq, Fintype

abbrev Medium := ℕ → Tag

/-- A physical bit stream has a left boundary and one binary square per positive address. -/
def fixed (b : ℕ → Bool) : Medium
  | 0 => .start
  | i+1 => .bit (b i)

/-- A finite advice word is presented between two read-only endmarkers. -/
def finiteWord (a : Word) : Medium
  | 0 => .start
  | i+1 => (a[i]?.map Tag.bit).getD .stop

inductive Op (Q W : Type) where
  | work (act : Bool → W → Instr Q W)
  | advice (act : Tag → Direction × (Q ⊕ Bool))

structure Program (Q W : Type) where
  start : Q
  load : Mark → W
  code : Q → Op Q W

structure Frame (Q W : Type) where
  pos : ℤ
  cursor : ℕ
  ctrl : Q ⊕ Bool
  tape : ℤ → W

def advance (i : ℕ) (cell : Tag) : Direction → ℕ
  | .stay => i
  | .left => if cell = .start then i else i-1
  | .right => if cell = .stop then i else i+1

namespace Program

variable {Q W : Type} (P : Program Q W)

def initial (x : Word) : Frame Q W := ⟨0,0,.inl P.start,P.load ∘ layout x []⟩

def stepWith (hop : ℕ → Tag → Direction → ℕ) (a : Medium) (c : Frame Q W) : Frame Q W :=
  match c.ctrl with
  | .inr _ => c
  | .inl q => match P.code q with
    | .work act =>
      let z := act (decide (c.pos=0)) (c.tape c.pos)
      ⟨c.pos+z.move.offset,c.cursor,z.next,Function.update c.tape c.pos z.write⟩
    | .advice act =>
      let z := act (a c.cursor)
      {c with cursor := hop c.cursor (a c.cursor) z.1, ctrl := z.2}

abbrev step := P.stepWith advance

def run (P : Program Q W) (a : Medium) (c : Frame Q W) : ℕ → Frame Q W
  | 0 => c
  | t+1 => P.step a (P.run a c t)

theorem run_add (a : Medium) (c : Frame Q W) (s t : ℕ) :
    P.run a c (s+t) = P.run a (P.run a c s) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (P.step a) ih

private theorem inc (i : ℕ) (b : Tag) (d : Direction) : advance i b d ≤ i+1 := by
  cases d <;> simp [advance] <;> split_ifs <;> omega

theorem step_cursor (a : Medium) (c : Frame Q W) : (P.step a c).cursor ≤ c.cursor+1 := by
  unfold step stepWith
  split
  · omega
  · split
    · exact Nat.le_succ _
    · exact inc _ _ _

theorem cursor_bound (a : Medium) (c : Frame Q W) (t : ℕ) :
    (P.run a c t).cursor ≤ c.cursor+t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    have h := P.step_cursor a (P.run a c t)
    rw [run]
    omega

theorem step_pos (a : Medium) (c : Frame Q W) :
    c.pos-1 ≤ (P.step a c).pos ∧ (P.step a c).pos ≤ c.pos+1 := by
  unfold step stepWith
  split
  · omega
  · split
    · rename_i act h
      let d := (act (decide (c.pos=0)) (c.tape c.pos)).move
      have offset (v : Direction) : -1 ≤ v.offset ∧ v.offset ≤ 1 := by cases v <;> decide
      have limits := offset d
      change c.pos-1 ≤ c.pos+d.offset ∧ c.pos+d.offset ≤ c.pos+1
      omega
    · dsimp only; omega

theorem position_bound (a : Medium) (c : Frame Q W) (t : ℕ) :
    c.pos-(t:ℤ) ≤ (P.run a c t).pos ∧ (P.run a c t).pos ≤ c.pos+t := by
  induction t with
  | zero => simp [run]
  | succ t ih =>
    have h := P.step_pos a (P.run a c t)
    rw [run]; simp only [Int.natCast_succ]; omega

/-- All mutable state and both cursor positions agree after truncating the stream. -/
theorem causal (a b : Medium) (c : Frame Q W) (t : ℕ)
    (same : ∀ i ≤ c.cursor+t, a i = b i) : P.run a c t = P.run b c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,← ih (fun i hi => same i (by omega))]
    have h := same _ ((P.cursor_bound a c t).trans (by omega))
    simp only [step,stepWith,h]

end Program

/-- Each existentially chosen finite table is shared by all input lengths. -/
structure Observer where
  Q : Type
  W : Type
  [finiteQ : Fintype Q]
  [finiteW : Fintype W]
  program : Program Q W

def Recognizes (O : Observer) (media : ℕ → Medium) (L : Language) : Prop :=
  ∃ p : Polynomial ℕ, ∀ x, ∃ t ≤ p.eval x.length,
    (O.program.run (media x.length) (O.program.initial x) t).ctrl = .inr (L x)

def WithBackground (L : Language) : Prop :=
  ∃ (O : Observer) (b : ℕ → Bool), Recognizes O (fun _ => fixed b) L

def WithAdvice (L : Language) : Prop :=
  ∃ (O : Observer) (a : ℕ → Word) (s : Polynomial ℕ),
    (∀ n, (a n).length ≤ s.eval n) ∧ Recognizes O (fun n => finiteWord (a n)) L

def prefixWord (b : ℕ → Bool) (d : ℕ) : Word := List.ofFn (fun i : Fin d => b i)

/-- After t instructions at most t physical background bits can have entered the observation. -/
theorem fixed_to_advice {L : Language} (h : WithBackground L) : WithAdvice L := by
  obtain ⟨O,b,p,works⟩ := h
  refine ⟨O,fun n => prefixWord b (p.eval n),p,by simp [prefixWord],p,?_⟩
  intro x
  obtain ⟨t,ht,out⟩ := works x
  refine ⟨t,ht,?_⟩
  apply Eq.trans _ out
  congr 1
  apply O.program.causal
  intro i hi
  change i ≤ 0+t at hi
  cases i with
  | zero => rfl
  | succ i =>
    have lt : i < p.eval x.length := by omega
    simp [finiteWord,prefixWord,fixed,List.getElem?_eq_getElem,lt]

end PhysicalPnp.BackgroundAdvice
