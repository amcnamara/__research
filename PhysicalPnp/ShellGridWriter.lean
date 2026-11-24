import PhysicalPnp.ShellGridWriterCounter

/-! Raw initialization of the two-buffer shell sweep. Each finite box address
is visited once. Application cursors keep their supplied numerical positions,
including positions in the interval being written. -/
namespace PhysicalPnp.ShellGridWriter
open ShellCursor ShellSerial

private def lookup (D : Device (d+1) A) (m : ℕ) (x w : Word) (j : ℕ) : Square (d+1) A :=
  if h : j < volume (d+1) m then entry D x w ((number m (d+1)).symm ⟨j,h⟩) else none

private def filled (D : Device (d+1) A) (m : ℕ) (x w : Word) (j a : ℕ) : Square (d+1) A :=
  let N := volume (d+1) m
  if N ≤ a ∧ a < N+j then lookup D m x w (a-N) else none

/-- The full prepared scratch address space, including cells outside the box interval. -/
def memory (D : Device (d+1) A) (m : ℕ) (x w : Word) : ℕ → Square (d+1) A :=
  filled D m x w (volume (d+1) m)

private theorem lookup_at (D : Device (d+1) A) (x w : Word) (p : Coord (d+1) m) :
    lookup D m x w ((number m (d+1)) p).val=entry D x w p := by
  simp [lookup,((number m (d+1)) p).isLt]

/-- The slot of every coordinate, including interiors, with original input
marks and both actual state buffers. -/
theorem memory_at (D : Device (d+1) A) (x w : Word) (p : Coord (d+1) m) :
    memory D m x w (volume (d+1) m+((number m (d+1)) p).val)=entry D x w p := by
  simpa [memory,filled,((number m (d+1)) p).isLt] using lookup_at D x w p

theorem memory_outside (D : Device (d+1) A) (m : ℕ) (x w : Word) (a : ℕ)
    (outside : a < volume (d+1) m ∨ volume (d+1) m+volume (d+1) m ≤ a) :
    memory D m x w a=none := by
  simp only [memory,filled,ite_eq_right_iff]
  intro h; omega

private theorem filled_zero (D : Device (d+1) A) (m : ℕ) (x w : Word) :
    filled D m x w 0=(fun _=>none) := by
  funext a; simp [filled]

private theorem write_filled (D : Device (d+1) A) (x w : Word) (p : Coord (d+1) m) :
    let N:=volume (d+1) m
    let j:=((number m (d+1)) p).val
    Function.update (filled D m x w j) (N+j) (entry D x w p)=filled D m x w (j+1) := by
  dsimp only
  let N:=volume (d+1) m
  let j:=((number m (d+1)) p).val
  funext a
  by_cases last : a=N+j
  · subst a
    rw [Function.update_self]
    have contains : N ≤ N+j ∧ N+j < N+(j+1) := by omega
    change entry D x w p=(if N ≤ N+j ∧ N+j < N+(j+1) then lookup D m x w (N+j-N) else none)
    rw [if_pos contains,Nat.add_sub_cancel_left,lookup_at]
  · rw [Function.update_of_ne last]
    have same : (N ≤ a ∧ a < N+j) ↔ (N ≤ a ∧ a < N+(j+1)) := by omega
    exact if_congr same rfl rfl

/-- Total cursor instruction budget. The two wall reads, raw read, and store
take four instructions per cell. Each of the d+1 digits costs at most m+2
instructions to process, followed by one exit decision. -/
def allowance (d m : ℕ) := volume (d+1) m*(5+(d+1)*(m+2))

section
variable [DecidableEq R] (D : Device (d+1) A) (P : Program R (Square (d+1) A) Q)
variable (m : ℕ) (x w : Word) (app : R→ℕ)

private def state (D : Device (d+1) A) (m : ℕ) (x w : Word) (app : R→ℕ)
    (p : Coord (d+1) m) (j : ℕ) : Bank (Reg (d+1) ⊕ R) (Square (d+1) A) :=
  Sizing.pack (regs (m+1) (volume (d+1) m+j) (fun i=>(p i).val)) ⟨app,filled D m x w j⟩

private theorem slot (p : Coord (d+1) m) :
    let j:=((number m (d+1)) p).val
    ∃t ≤ 5+(d+1)*(m+2), Path (program D P) x w (.inl .low) (state D m x w app p j) t
      (.inl (if finished (upper p) then .body P.start else .low)) (state D m x w app (after p) (j+1)) := by
  let j:=((number m (d+1)) p).val
  let N:=volume (d+1) m
  have a:=write_cell D P x w p (N+j) (⟨app,filled D m x w j⟩ : Bank R (Square (d+1) A))
  rw [show Function.update (filled D m x w j) (N+j) (entry D x w p)=filled D m x w (j+1) from write_filled ..] at a
  obtain ⟨t,h,b⟩:=advance_cell D P x w p (N+j+1)
    (⟨app,filled D m x w (j+1)⟩ : Bank R (Square (d+1) A))
  exact ⟨4+t,by omega,a.join b⟩

private theorem remaining (u : ℕ) (p : Coord (d+1) m)
    (room : ((number m (d+1)) p).val+u=volume (d+1) m) :
    ∃t ≤ u*(5+(d+1)*(m+2)), ∃ls : Reg (d+1)→ℕ,
      Path (program D P) x w (.inl .low) (state D m x w app p ((number m (d+1)) p).val) t
      (.inl (.body P.start)) (Sizing.pack ls ⟨app,memory D m x w⟩) := by
  induction u generalizing p with
  | zero =>
    have lt:=((number m (d+1)) p).isLt
    omega
  | succ u ih =>
    obtain ⟨a,ha,first⟩:=slot D P m x w app p
    cases done_ : finished (upper p) with
    | false =>
      have inc:=(advance_cases p).1 done_
      obtain ⟨b,hb,ls,rest⟩:=ih (after p) (by omega)
      rw [inc] at rest
      simp only [done_,Bool.false_eq_true,if_false] at first
      exact ⟨a+b,by rw [Nat.succ_mul]; omega,ls,first.join rest⟩
    | true =>
      have full:=(advance_cases p).2 done_
      have noMore : u=0 := by omega
      subst u
      rw [full] at first
      simp only [done_,if_true] at first
      exact ⟨a,by simpa using ha,_,first⟩

/-- A blank track and fixed numerical cursor offsets construct the shell.
The theorem quantifies over every continuation and every placement of its
application cursors. -/
theorem prepare : ∃t ≤ allowance d m, ∃ls : Reg (d+1)→ℕ,
    Path (program D P) x w (.inl .low) (Sizing.pack (positions d m) ⟨app,fun _=>none⟩) t
      (.inl (.body P.start)) (Sizing.pack ls ⟨app,memory D m x w⟩) := by
  let p : Coord (d+1) m := fun _=>0
  have first : ((number m (d+1)) p).val=0 := zero_number m (d+1)
  have all := remaining D P m x w app (volume (d+1) m) p (by rw [first,zero_add])
  simpa only [first,state,Nat.add_zero,filled_zero,positions,p,Fin.val_zero,allowance] using all
end
end PhysicalPnp.ShellGridWriter
