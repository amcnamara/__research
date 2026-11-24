import PhysicalPnp.ShellCursor

/-! Tape layout and physical cost of one shared-array instruction. Each unary
address has one flag at its current location. An instruction clears that flag,
writes one work symbol, moves the flag by at most one square, and returns home. -/

namespace PhysicalPnp.ShellCursor.Tape

open ConeLoader

@[ext] structure Cell (R A : Type) where
  origin : Bool
  raw : Mark
  work : A
  flags : R → Bool

instance [Fintype R] [DecidableEq R] [Fintype A] : Fintype (Cell R A) :=
  Fintype.ofEquiv (Bool × Mark × A × (R → Bool))
    ⟨fun c => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩, fun c => (c.origin, c.raw, c.work, c.flags),
      fun _ => rfl, fun _ => rfl⟩

inductive Phase (R Q : Type)
  | boot
  | seek (q : Q)
  | install (r : R) (k : Q ⊕ Bool)
  | home (k : Q ⊕ Bool)
  deriving Fintype

def resume : Q ⊕ Bool → Phase R Q ⊕ Bool
  | .inl q => .inl (.seek q)
  | .inr b => .inr b

private def actualMove (d : Direction) (zero : Bool) : Direction :=
  match d with
  | .left => if zero then .stay else .left
  | _ => d

private theorem move_pos (d : Direction) (i : ℕ) :
    (i : ℤ) + (actualMove d (decide (i = 0))).offset = (advance d i : ℕ) := by
  cases d <;> cases i <;> simp [actualMove, advance, Direction.offset]

private def clear [DecidableEq R] (c : Cell R A) (r : R) (v : A) : Cell R A :=
  {c with work := v, flags := Function.update c.flags r false}

private def install [DecidableEq R] (c : Cell R A) (r : R) : Cell R A :=
  {c with flags := Function.update c.flags r true}

def table [DecidableEq R] (P : Program R A Q) : Table (Phase R Q) (Cell R A) where
  start := .boot
  input m := ⟨false, m, P.blank, fun _ => false⟩
  act
    | .boot, c => ⟨.stay, .inl (.seek P.start), {c with origin := true, flags := fun _ => true}⟩
    | .seek q, c =>
      let r := P.select q
      if c.flags r then
        let a := P.act q ⟨c.raw, c.work, c.origin, c.flags⟩
        ⟨actualMove a.move c.origin, .inl (.install r a.next), clear c r a.write⟩
      else ⟨.right, .inl (.seek q), c⟩
    | .install r k, c => ⟨.stay, .inl (.home k), install c r⟩
    | .home k, c => if c.origin then ⟨.stay, resume k, c⟩ else ⟨.left, .inl (.home k), c⟩

private def workAt (blank : A) (mem : ℕ → A) : ℤ → A
  | .ofNat n => mem n
  | .negSucc _ => blank

def memory (P : Program R A Q) (x w : Word) (b : Bank R A) (j : ℤ) : Cell R A :=
  ⟨decide (j=0), layout x w j, workAt P.blank b.mem j, fun s => decide (j=(b.pos s : ℤ))⟩

def frame (P : Program R A Q) (x w : Word) (k : Q ⊕ Bool) (b : Bank R A) :
    Frame (Phase R Q) (Cell R A) := ⟨0, resume k, memory P x w b⟩

theorem boot [DecidableEq R] (P : Program R A Q) (x w : Word) :
    (table P).step ((table P).initialPair x w) = frame P x w (.inl P.start) (initial P) := by
  simp only [Table.step, Table.initialPair, table, frame, resume, Direction.offset, add_zero]
  congr 1
  funext j
  cases j with
  | ofNat n =>
    cases n with
    | zero => simp [Function.update_apply, Function.comp_def, memory, initial, workAt]
    | succ n =>
      have ne : (n:ℤ)+1 ≠ 0 := by omega
      simp [Function.update_apply, Function.comp_def, memory, initial, workAt, ne]
  | negSucc n => simp [Function.update_apply, Function.comp_def, memory, initial, workAt]

private theorem retag [DecidableEq R] (P : Program R A Q) (x w : Word)
    (b : Bank R A) (r : R) (a : Action Q A) :
    let old := memory P x w b
    let i := b.pos r
    let j := advance a.move i
    let cleared := Function.update old (i : ℤ) (clear (old i) r a.write)
    Function.update cleared (j : ℤ) (install (cleared j) r) = memory P x w (store b r a) := by
  funext z
  cases z with
  | negSucc n =>
    ext s <;> simp [Function.update_apply, memory, workAt, store]
    split_ifs <;> simp
  | ofNat n =>
    by_cases src : n = b.pos r <;> by_cases dst : n = advance a.move (b.pos r) <;>
      ext s <;> simp_all [Function.update_apply, memory, workAt, store, clear, install] <;>
      split_ifs <;> simp_all

private theorem walk (P : Table K C) (tape : ℤ → C) (p : ℤ) (q : K)
    (d : Direction) (n : ℕ)
    (path : ∀ j : ℕ, j<n → let i := p+(j:ℤ)*d.offset
      P.act q (tape i) = ⟨d, .inl q, tape i⟩) :
    P.run ⟨p, .inl q, tape⟩ n = ⟨p+(n:ℤ)*d.offset, .inl q, tape⟩ := by
  induction n with
  | zero => simp [Table.run]
  | succ n ih =>
    rw [Table.run, ih (fun j hj => path j (by omega))]
    simp [Table.step, path n (by omega), Int.add_mul, add_assoc]

private theorem seek [DecidableEq R] (P : Program R A Q) (x w : Word) (b : Bank R A) (q : Q) :
    (table P).run (frame P x w (.inl q) b) (b.pos (P.select q)) =
      ⟨b.pos (P.select q), .inl (.seek q), memory P x w b⟩ := by
  have h := walk (table P) (memory P x w b) 0 (.seek q) .right (b.pos (P.select q))
  simp only [Direction.offset, mul_one, zero_add] at h
  exact h (fun j hj => by simp [table, memory, Nat.ne_of_lt hj])

private theorem home [DecidableEq R] (P : Program R A Q) (x w : Word) (b : Bank R A)
    (k : Q ⊕ Bool) (p : ℕ) :
    (table P).run ⟨p, .inl (.home k), memory P x w b⟩ (p+1) = frame P x w k b := by
  have h := walk (table P) (memory P x w b) p (.home k) .left p
  simp only [Direction.offset, mul_neg, mul_one, add_neg_cancel] at h
  rw [Table.run, h (fun j hj => by
    have ne : (p:ℤ) + -(j:ℤ) ≠ 0 := by omega
    simp [table, memory, ne])]
  simp [frame, Table.step, table, memory, Direction.offset]

/-- Exact native transitions for an array operation, from rest at the origin
to rest at the origin. The write and the moving flag also work on a shared cursor. -/
theorem instruction [DecidableEq R] (P : Program R A Q) (x w : Word) (q : Q) (b : Bank R A) :
    let r := P.select q
    let a := P.act q (view x w b r)
    let i := b.pos r
    (table P).run (frame P x w (.inl q) b) (i + 2 + (advance a.move i + 1)) =
      frame P x w (step P x w q b).1 (step P x w q b).2 := by
  let r := P.select q
  let a := P.act q (view x w b r)
  let i := b.pos r
  let j := advance a.move i
  let old := memory P x w b
  let cleared := Function.update old (i:ℤ) (clear (old i) r a.write)
  have seen : (⟨(old i).raw, (old i).work, (old i).origin, (old i).flags⟩ : View R A) =
      view x w b r := by simp [old, i, memory, view, workAt]
  have hit : (old i).flags (P.select q) = true := by simp [old, i, r, memory]
  have marked : (old i).origin = decide (i=0) := by simp [old, memory]
  have fetch : (table P).step ⟨i, .inl (.seek q), old⟩ =
      ⟨j, .inl (.install r a.next), cleared⟩ := by
    simp only [Table.step, table, hit, if_true]
    rw [seen, marked]
    exact congrArg (fun v => (⟨v, .inl (.install r a.next), cleared⟩ : Frame (Phase R Q) _))
      (move_pos a.move i)
  have tag : (table P).step ⟨j, .inl (.install r a.next), cleared⟩ =
      ⟨j, .inl (.home a.next), memory P x w (store b r a)⟩ := by
    simp only [Table.step, table, Direction.offset, add_zero]
    exact congrArg (fun v => (⟨j, .inl (.home a.next), v⟩ : Frame (Phase R Q) _))
      (retag P x w b r a)
  have reached : (table P).run (frame P x w (.inl q) b) (i+2) =
      ⟨j, .inl (.home a.next), memory P x w (store b r a)⟩ := by
    change (table P).step ((table P).step ((table P).run _ (b.pos (P.select q)))) = _
    rw [seek P x w b q]
    exact (congrArg (table P).step fetch).trans tag
  change (table P).run _ ((i+2)+(j+1)) = _
  rw [Table.run_add, reached]
  exact home P x w (store b r a) a.next j

end PhysicalPnp.ShellCursor.Tape
