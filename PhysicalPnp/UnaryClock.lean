import PhysicalPnp.ClockProgram
import PhysicalPnp.ConeLoaderTable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi

/-! A one-head implementation of bounded-loop polynomial clocks. A finite
track stores each register by a marker at its value. The delimiter stays at n. -/

namespace PhysicalPnp.UnaryClock

open ClockProgram ConeLoader

variable {R Q : Type}

@[ext] structure Cell (R : Type) where
  origin : Bool
  delimiter : Bool
  marked : Option R → Bool

instance [Fintype R] [DecidableEq R] : Fintype (Cell R) :=
  Fintype.ofEquiv (Bool × Bool × (Option R → Bool))
    ⟨fun t => ⟨t.1,t.2.1,t.2.2⟩, fun c => (c.origin,c.delimiter,c.marked), fun _ => rfl, fun _ => rfl⟩

inductive Mode (Q R : Type) where
  | boot
  | seek (pc : Option Q)
  | put (track : Option R) (pc : Option Q)
  | home (pc : Option Q)
  | reset (track : Option R) (pc : Option Q)
  deriving Fintype

private def setBit [DecidableEq R] (c : Cell R) (r : Option R) (bit : Bool) :=
  {c with marked := Function.update c.marked r bit}

def value (b : Bank R) : Option R → ℕ
  | none => b.out
  | some r => b.reg r

private def setValue [DecidableEq R] (b : Bank R) : Option R → ℕ → Bank R
  | none, k => {b with out := k}
  | some r, k => {b with reg := Function.update b.reg r k}

private theorem value_set [DecidableEq R] (b : Bank R) (r : Option R) (k : ℕ) :
    value (setValue b r k) = Function.update (value b) r k := by
  funext j
  cases r <;> cases j <;> simp [setValue, value, Function.update_apply]

abbrev Graph (R Q : Type) := Q → Op R (Option Q)

private def track (code : Graph R Q) : Option Q → Option R
  | none => none
  | some q => match code q with
    | .emit _ => none
    | .count r _ _ => some r

private def found [DecidableEq R] (code : Graph R Q) (pc : Option Q) (c : Cell R) :
    Instr (Mode Q R) (Cell R) :=
  match pc with
  | none => ⟨.stay, .inr true, c⟩
  | some q => match code q with
    | .emit next => ⟨.right, .inl (.put none next), setBit c none false⟩
    | .count r body done => if c.delimiter then
        ⟨.stay, .inl (.reset (some r) done), setBit c (some r) false⟩
      else ⟨.right, .inl (.put (some r) body), setBit c (some r) false⟩

private def inputCell (m : Mark) : Cell R := ⟨false, decide (m = .delimiter), fun _ => false⟩

def table [DecidableEq R] (code : Graph R Q) (start : Option Q) : Table (Mode Q R) (Cell R) where
  start := .boot
  input := inputCell
  act mode c := match mode with
    | .boot => ⟨.stay, .inl (.seek start), {c with origin := true, marked := fun _ => true}⟩
    | .seek pc => if c.marked (track code pc) then found code pc c
      else ⟨.right, .inl (.seek pc), c⟩
    | .put r pc => ⟨.stay, .inl (.home pc), setBit c r true⟩
    | .home pc => if c.origin then ⟨.stay, .inl (.seek pc), c⟩ else ⟨.left, .inl (.home pc), c⟩
    | .reset r pc => if c.origin then ⟨.stay, .inl (.seek pc), setBit c r true⟩
      else ⟨.left, .inl (.reset r pc), c⟩

def memory (n : ℕ) (b : Bank R) (i : ℤ) : Cell R :=
  ⟨decide (i=0), decide (i=n), fun r => decide (i=value b r)⟩

private def markAt [DecidableEq R] (a : ℤ → Cell R) (p : ℤ) (r : Option R) (on : Bool) :=
  Function.update a p (setBit (a p) r on)

@[simp] private theorem mark_origin [DecidableEq R] (a : ℤ → Cell R) (p : ℤ) (r : Option R)
    (b : Bool) (j : ℤ) : (markAt a p r b j).origin = (a j).origin := by
  by_cases h : j=p <;> simp [markAt, Function.update_apply, h, setBit]

private theorem mark_bit [DecidableEq R] (a : ℤ → Cell R) (p : ℤ) (r : Option R) (b : Bool)
    (j : ℤ) (q : Option R) :
    (markAt a p r b j).marked q = if j=p ∧ q=r then b else (a j).marked q := by
  by_cases h : j=p <;> by_cases e : q=r <;> simp [markAt, setBit, Function.update_apply, h, e]

private theorem move_marker [DecidableEq R] (n : ℕ) (b : Bank R) (r : Option R) (k : ℕ) :
    markAt (markAt (memory n b) (value b r) r false) k r true = memory n (setValue b r k) := by
  funext j
  apply Cell.ext
  · simp [memory]
  · by_cases old : j=(value b r : ℤ) <;> by_cases dest : j=(k:ℤ) <;>
      simp_all [markAt, Function.update_apply, setBit, memory]
  · funext q
    rw [mark_bit, mark_bit]
    simp only [memory, value_set, Function.update_apply]
    by_cases e : q=r <;> by_cases dest : j=(k:ℤ) <;> by_cases old : j=(value b r : ℤ) <;>
      simp_all

private def live (a : ℤ → Cell R) (p : ℤ) (q : Mode Q R) : Frame (Mode Q R) (Cell R) :=
  ⟨p,.inl q,a⟩

private theorem walk (P : Table (Mode Q R) (Cell R)) (a : ℤ → Cell R) (p : ℤ) (q : Mode Q R)
    (dir : Direction) (k : ℕ)
    (acts : ∀ j : ℕ, j<k → let place := p+(j:ℤ)*dir.offset
      P.act q (a place) = ⟨dir,.inl q,a place⟩) :
    P.run (live a p q) k = live a (p+(k:ℤ)*dir.offset) q := by
  induction k with
  | zero => simp [Table.run]
  | succ k ih =>
    rw [Table.run, ih (fun j hj => acts j (by omega))]
    simp [Table.step, live, acts k (by omega), Int.add_mul, add_assoc]

private theorem find_mark [DecidableEq R] (code : Graph R Q) (start pc : Option Q) (n : ℕ) (b : Bank R) :
    let k := value b (track code pc)
    (table code start).run (live (memory n b) 0 (.seek pc)) k =
      live (memory n b) k (.seek pc) := by
  let k := value b (track code pc)
  have w := walk (table code start) (memory n b) 0 (.seek pc) .right k
  simp only [Direction.offset, mul_one, zero_add] at w
  exact w fun j hj => by
    have ne : j ≠ value b (track code pc) := Nat.ne_of_lt hj
    simp [table, memory, ne]

private theorem go_home [DecidableEq R] (code : Graph R Q) (start pc : Option Q) (a : ℤ → Cell R)
    (origin : ∀ j, (a j).origin = decide (j=0)) (k : ℕ) :
    (table code start).run (live a k (.home pc)) (k+1) = live a 0 (.seek pc) := by
  have walkHome := walk (table code start) a k (.home pc) .left k
  simp only [Direction.offset, mul_neg, mul_one, add_neg_cancel] at walkHome
  rw [Table.run, walkHome (fun j hj => by
    have ne : (k:ℤ) + -(j:ℤ) ≠ 0 := by omega
    simp [table, origin, ne])]
  simp [Table.step, live, table, origin, Direction.offset]

private theorem go_reset [DecidableEq R] (code : Graph R Q) (start pc : Option Q) (a : ℤ → Cell R)
    (origin : ∀ j, (a j).origin = decide (j=0)) (k : ℕ) (r : Option R) :
    (table code start).run (live a k (.reset r pc)) (k+1) = live (markAt a 0 r true) 0 (.seek pc) := by
  have walkHome := walk (table code start) a k (.reset r pc) .left k
  simp only [Direction.offset, mul_neg, mul_one, add_neg_cancel] at walkHome
  rw [Table.run, walkHome (fun j hj => by
    have ne : (k:ℤ) + -(j:ℤ) ≠ 0 := by omega
    simp [table, origin, ne])]
  simp [markAt, Table.step, live, table, origin, Direction.offset]

private theorem bump [DecidableEq R] (code : Graph R Q) (start pc next : Option Q)
    (n : ℕ) (b : Bank R) (r : Option R) (sel : track code pc = r)
    (action : let cell := memory n b (value b r)
      found code pc cell = ⟨.right, .inl (.put r next), setBit cell r false⟩) :
    let k := value b r
    (table code start).run (live (memory n b) 0 (.seek pc)) (2*k+4) =
      live (memory n (setValue b r (k+1))) 0 (.seek next) := by
  let k := value b r
  let a := memory n b
  let erased := markAt a k r false
  let placed := markAt erased (k+1 : ℕ) r true
  let P := table code start
  have seek := find_mark code start pc n b
  dsimp only at seek
  rw [sel] at seek
  have marked : (a k).marked r = true := by simp [a,k,memory]
  have clear : P.step (live a k (.seek pc)) = live erased (k+1 : ℕ) (.put r next) := by
    simp only [P, Table.step, live, table, sel, marked, if_true, action, Direction.offset,
      Nat.cast_succ, erased, markAt, a, k]
  have place : P.step (live erased (k+1 : ℕ) (.put r next)) = live placed (k+1 : ℕ) (.home next) := by
    simp [P, Table.step, live, table, placed, markAt, Direction.offset]
  have origin j : (placed j).origin = decide (j=0) := by simp [placed,erased,a,memory]
  have ret := go_home code start next placed origin (k+1)
  have front : P.run (live a 0 (.seek pc)) (k+1+1) = live placed (k+1 : ℕ) (.home next) := by
    change P.step (P.step (P.run (live a 0 (.seek pc)) k)) = _
    rw [seek, clear, place]
  change P.run (live a 0 (.seek pc)) (2*k+4) = _
  rw [show 2*k+4=(k+1+1)+(k+1+1) by omega, Table.run_add, front, ret]
  exact congrArg (fun mem => live mem 0 (.seek next : Mode Q R)) (move_marker n b r (k+1))

private theorem reset [DecidableEq R] (code : Graph R Q) (start pc next : Option Q)
    (n : ℕ) (b : Bank R) (r : Option R) (sel : track code pc = r)
    (action : let cell := memory n b (value b r)
      found code pc cell = ⟨.stay, .inl (.reset r next), setBit cell r false⟩) :
    let k := value b r
    (table code start).run (live (memory n b) 0 (.seek pc)) (2*k+2) =
      live (memory n (setValue b r 0)) 0 (.seek next) := by
  let k := value b r
  let a := memory n b
  let erased := markAt a k r false
  let P := table code start
  have seek := find_mark code start pc n b
  dsimp only at seek
  rw [sel] at seek
  have marked : (a k).marked r = true := by simp [a,k,memory]
  have clear : P.step (live a k (.seek pc)) = live erased k (.reset r next) := by
    simp only [P, Table.step, live, table, sel, marked, if_true, action, Direction.offset, add_zero,
      erased, markAt, a, k]
  have origin j : (erased j).origin = decide (j=0) := by simp [erased,a,memory]
  have ret := go_reset code start next erased origin k r
  have front : P.run (live a 0 (.seek pc)) (k+1) = live erased k (.reset r next) := by
    change P.step (P.run (live a 0 (.seek pc)) k) = _
    rw [seek, clear]
  change P.run (live a 0 (.seek pc)) (2*k+2) = _
  rw [show 2*k+2=(k+1)+(k+1) by omega, Table.run_add, front, ret]
  exact congrArg (fun mem => live mem 0 (.seek next : Mode Q R)) (move_marker n b r 0)

private theorem instruction [DecidableEq R] (code : Graph R Q) (start : Option Q)
    (n : ℕ) (q : Q) (b : Bank R) :
    let result := (code q).exec n b
    ∃ u ≤ 2*value b (track code (some q))+4,
      (table code start).run (live (memory n b) 0 (.seek (some q))) u =
        live (memory n result.2) 0 (.seek result.1) := by
  dsimp only
  cases op : code q with
  | emit next =>
    refine ⟨_, le_rfl, ?_⟩
    have sel : track code (some q) = none := by simp [track,op]
    rw [sel]
    exact bump code start (some q) next n b none sel (by simp [found,op])
  | count r body done =>
    have sel : track code (some q) = some r := by simp [track,op]
    rw [sel]
    by_cases finish : b.reg r = n
    · refine ⟨_, show 2*value b (some r)+2 ≤ 2*value b (some r)+4 by omega, ?_⟩
      simp only [Op.exec, if_pos finish]
      exact reset code start (some q) done n b (some r) sel (by simp [found,op,memory,value,finish])
    · refine ⟨_, le_rfl, ?_⟩
      simp only [Op.exec, if_neg finish]
      exact bump code start (some q) body n b (some r) sel (by simp [found,op,memory,value,finish])

private def Bounded (b : Bank R) (h : ℕ) := ∀ r, value b r ≤ h

private theorem next_bound [DecidableEq R] {n : ℕ} (op : Op R (Option Q)) {b : Bank R}
    {h : ℕ} (bounded : Bounded b h) : Bounded (op.exec n b).2 (h+1) := by
  intro j
  cases op with
  | emit =>
    cases j with
    | none => exact Nat.succ_le_succ (bounded none)
    | some r => exact (bounded (some r)).trans (by omega)
  | count r body done =>
    have keep (k : ℕ) (hk : k ≤ h+1) : value (setValue b (some r) k) j ≤ h+1 := by
      rw [value_set]
      by_cases hit : j=some r
      · rw [hit, Function.update_self]
        exact hk
      · simpa [Function.update_of_ne hit] using (bounded j).trans (Nat.le_succ h)
    by_cases endLoop : b.reg r = n
    · simpa only [Op.exec, if_pos endLoop] using keep 0 (Nat.zero_le _)
    · simpa only [Op.exec, if_neg endLoop] using keep (b.reg r + 1) (Nat.succ_le_succ (bounded (some r)))

private theorem follows [DecidableEq R] {code : Graph R Q} (start : Option Q)
    {n ticks : ℕ} {beginPc endPc : Option Q} {b c : Bank R}
    (path : Path code n beginPc b ticks endPc c) (h : ℕ) (low : Bounded b h) :
    ∃ u ≤ ticks*(2*(h+ticks)+4),
      (table code start).run (live (memory n b) 0 (.seek beginPc)) u =
        live (memory n c) 0 (.seek endPc) := by
  induction path generalizing h with
  | nil => exact ⟨0, Nat.zero_le _, rfl⟩
  | @step q b ticks last z more ih =>
    obtain ⟨u, hu, done⟩ := instruction code start n q b
    obtain ⟨v, hv, finish⟩ := ih (h+1) (next_bound (code q) low)
    have small := low (track code (some q))
    refine ⟨u+v, ?_, ?_⟩
    · calc
        _ ≤ (2*(h+(ticks+1))+4) + ticks*(2*((h+1)+ticks)+4) := Nat.add_le_add (by omega) hv
        _ = _ := by ring
    · rw [Table.run_add, done, finish]

private theorem list_delimiter (x w : Word) (i : ℕ) :
    ((x.map Mark.bit ++ .delimiter :: w.map Mark.bit)[i]?).getD .blank = .delimiter ↔ i=x.length := by
  induction x generalizing i with
  | nil =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.map_nil, List.nil_append, List.getElem?_cons_succ, List.getElem?_map,
        List.length_nil, Nat.succ_ne_zero, iff_false]
      cases h : w[i]? with
      | none => simp
      | some bit => simp
  | cons b x ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih i

private theorem layout_delimiter (x w : Word) (j : ℤ) : layout x w j = .delimiter ↔ j = x.length := by
  by_cases neg : j < 0
  · have ne : j ≠ (x.length:ℤ) := by omega
    simp [layout,neg,ne]
  simp only [layout, if_neg neg, List.append_assoc, List.cons_append, List.nil_append]
  rw [list_delimiter]
  omega

private def zeroBank (R : Type) : Bank R := ⟨0,fun _ => 0⟩

private theorem boot [DecidableEq R] (code : Graph R Q) (start : Option Q) (x w : Word) :
    (table code start).run ((table code start).initialPair x w) 1 =
      live (memory x.length (zeroBank R)) 0 (.seek start) := by
  change live (Function.update (inputCell ∘ layout x w) 0
    ⟨true,decide (layout x w 0 = .delimiter),fun _ => true⟩) 0 (.seek start) = _
  unfold live
  congr 1
  funext j
  have all r : value (zeroBank R) r = 0 := by cases r <;> rfl
  by_cases atOrigin : j=0
  · subst j
    simp [memory,all,layout_delimiter]
  · simp [Function.update_of_ne atOrigin, Function.comp_def, inputCell, memory,all,atOrigin,layout_delimiter]

private theorem finish [DecidableEq R] (code : Graph R Q) (start : Option Q) (n : ℕ) (b : Bank R) :
    (table code start).run (live (memory n b) 0 (.seek none)) (b.out+1) =
      ⟨(b.out:ℤ),.inr true,memory n b⟩ := by
  have search := find_mark code start none n b
  change (table code start).run (live (memory n b) 0 (.seek none)) b.out =
    live (memory n b) (b.out:ℤ) (.seek none) at search
  rw [Table.run,search]
  simp [Table.step,live,table,track,found,memory,value,Direction.offset]

/-- For every natural-coefficient polynomial there is one actual tape machine
that starts on the raw input and halts with its head at p(input length), in polynomial time. -/
theorem polynomial_pair_deadline (p : Polynomial ℕ) : ConeLoader.PairDeadline p := by
  obtain ⟨d,s,safe,poly⟩ := polynomial_script p
  let P := table s.code s.start
  let states := Fintype.equivFin (Mode s.Node (Fin d))
  let alphabet := Fintype.equivFin (Cell (Fin d))
  refine ⟨P.machine states alphabet, 1+s.ticks*(2*s.ticks+4)+(p+1), fun x w => ?_⟩
  let n := x.length
  let b := zeroBank (Fin d)
  let final := {b with out := p.eval n}
  have path := s.executes safe n b (fun _ _ => rfl)
  rw [poly] at path
  have sz : Bounded b 0 := by intro r; cases r <;> exact le_refl 0
  obtain ⟨u,hu,exec⟩ := follows s.start path 0 sz
  have zeroOut : b.out = 0 := rfl
  rw [zeroOut, Nat.zero_add] at exec
  change P.run (live (memory n b) 0 (.seek s.start)) u = live (memory n final) 0 (.seek none) at exec
  have finalRun : P.run (P.initialPair x w) ((1+u)+(p.eval n+1)) =
      ⟨Int.ofNat (p.eval n), .inr true, memory n final⟩ := by
    rw [Table.run_add, Table.run_add P _ 1 u, boot, exec]
    exact finish s.code s.start n final
  refine ⟨_, ?_, true, P.machine_halts_pair states alphabet x w _ true (congrArg Frame.ctrl finalRun), ?_⟩
  · simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_one,
      Nat.zero_add] using Nat.add_le_add_right (Nat.add_le_add_left hu 1) (p.eval n+1)
  · rw [P.machine_pos_pair states alphabet]
    exact congrArg Frame.pos finalRun

theorem polynomial_deadline (p : Polynomial ℕ) : ConeLoader.Deadline p :=
  (polynomial_pair_deadline p).single

end PhysicalPnp.UnaryClock
