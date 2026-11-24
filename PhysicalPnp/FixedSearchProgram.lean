import PhysicalPnp.BinarySATRaw
import PhysicalPnp.ConeLoaderTable
import Mathlib.Data.Nat.Pairing

/-! A public binary catalog of ordinary tape programs. A program is a
table of numerical instructions. Zero and one are halts, and control
addresses from two onwards are live. Arbitrary finite native transition
tables have descriptions in the same catalog. -/
namespace PhysicalPnp.FixedSearch.Program

structure Instruction where
  move : Direction
  next : ℕ
  write : ℕ
  deriving DecidableEq

abbrev Table := List (List Instruction)

def moveCode : Direction → ℕ
  | .left => 0 | .stay => 1 | .right => 2

def moveOf : ℕ → Direction
  | 0 => .left | 1 => .stay | _ => .right

def pack (op : Instruction) := Nat.pair op.next (Nat.pair op.write (moveCode op.move))

def unpack (n : ℕ) : Instruction :=
  let (pc,tail) := Nat.unpair n
  let (data,dir) := Nat.unpair tail
  ⟨moveOf dir,pc,data⟩

@[simp] theorem unpack_pack (op : Instruction) : unpack (pack op) = op := by
  obtain ⟨m,n,s⟩ := op
  cases m <;> simp [pack,unpack,Nat.unpair_pair,moveCode,moveOf]

def spelling (tab : Table) : Word :=
  BinarySATRaw.code (tab.map (List.map fun op => ((pack op).bits,false)))

def decode (bits : Word) : Table :=
  ((HistoryCNF.parse bits).getD []).map (List.map fun l => unpack l.1)

@[simp] theorem decode_spelling (tab : Table) : decode (spelling tab) = tab := by
  have restore (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
    induction n using Nat.binaryRec' with
    | z => simp
    | f b n h ih => simp [Nat.bits_append_bit n b h,ih]
  simp [spelling,decode,BinarySATRaw.parse_code,BinarySATRaw.meaning,BinarySATRaw.value,
    List.map_map,Function.comp_def,restore]

def symbol {a : ℕ} (s : Symbol a) := (ConeLoader.symbolIndex a s).val

def label {q : ℕ} : Control q → ℕ
  | .halt false => 0 | .halt true => 1 | .live j => j.val+2

def encodeAction (a : Action q n) : Instruction := ⟨a.move,label a.control,symbol a.write⟩

def source (M : Machine) : Table :=
  List.ofFn fun q : Fin (M.extraStates+1) => List.ofFn fun a : Fin (4+M.workSymbols) =>
    encodeAction (M.transition q ((ConeLoader.symbolIndex _).symm a))

def fallback : Instruction := ⟨.stay,0,0⟩

def lookup (tab : Table) (pc cell : ℕ) : Instruction :=
  ((tab[pc]?.getD [])[cell]?).getD fallback

theorem lookup_source (M : Machine) (q : Fin (M.extraStates+1)) (a : Symbol M.workSymbols) :
    lookup (source M) q.val (symbol a) = encodeAction (M.transition q a) := by
  simp only [source,lookup,symbol,List.getElem?_ofFn,dif_pos q.isLt,Option.getD_some,
    dif_pos ((ConeLoader.symbolIndex _ a).isLt),Fin.eta,Equiv.symm_apply_apply]

def readCell (input : Word) (i : ℤ) : List (ℤ × ℕ) → ℕ
  | [] => (ConeLoader.markIndex (layout input [] i)).val
  | (j,s)::rest => if i=j then s else readCell input i rest

structure State where
  pc : ℕ
  pos : ℤ
  writes : List (ℤ × ℕ)

def initial : State := ⟨2,0,[]⟩

def step (tab : Table) (input : Word) (s : State) : State :=
  match s.pc with
  | 0 | 1 => s
  | q+2 =>
    let op := lookup tab q (readCell input s.pos s.writes)
    ⟨op.next,s.pos+op.move.offset,(s.pos,op.write)::s.writes⟩

def run (tab : Table) (input : Word) : ℕ → State
  | 0 => initial
  | t+1 => step tab input (run tab input t)

def answer (tab : Table) (t : ℕ) (input : Word) : Bool := (run tab input t).pc == 1

private def Models (M : Machine) (input : Word) (s : State) (c : M.Config) : Prop :=
  s.pc = label c.control ∧ s.pos = c.pos ∧ ∀ i, readCell input i s.writes = symbol (c.tape i)

private theorem erase_halt (M : Machine) (c : M.Config) (b : Bool) (h : c.control = .halt b) :
    M.step c = c := by
  obtain ⟨pos,head,tape⟩ := c
  cases h
  simp [Machine.step,Machine.action,Direction.offset]

private theorem model_step (M : Machine) (x : Word) {s : State} {c : M.Config}
    (rep : Models M x s c) : Models M x (step (source M) x s) (M.step c) := by
  obtain ⟨ctrl,pos,cells⟩ := rep
  cases h : c.control with
  | halt b =>
    rw [erase_halt M c b h]
    cases b <;> simpa [step,ctrl,h,label] using (show Models M x s c from ⟨ctrl,pos,cells⟩)
  | live q =>
    simp only [step,ctrl,h,label,pos,cells,lookup_source,encodeAction,Machine.step,Machine.action,Models]
    refine ⟨trivial,trivial,?_⟩
    intro i
    by_cases same : i=c.pos <;> simp [readCell,Function.update_apply,same,cells]

theorem native (M : Machine) (x : Word) (t : ℕ) :
    (run (source M) x t).pc = label (M.run (M.initial x []) t).control := by
  have full : Models M x (run (source M) x t) (M.run (M.initial x []) t) := by
    induction t with
    | zero => exact ⟨rfl,rfl,fun _ => rfl⟩
    | succ t ih => exact model_step M x ih
  exact full.1

theorem simulate_halt (M : Machine) (x : Word) {t u : ℕ} {b : Bool} (more : t ≤ u)
    (halts : (M.run (M.initial x []) t).control = .halt b) :
    answer (decode (spelling (source M))) u x = b := by
  rw [decode_spelling,answer,native,M.halt_persists _ more halts]
  cases b <;> rfl

end PhysicalPnp.FixedSearch.Program
