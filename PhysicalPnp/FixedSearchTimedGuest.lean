import PhysicalPnp.FixedSearchTableSpace

/-! Compile any numbered guest and its requested horizon to a finite
ordinary transition table. The first u transitions reproduce its tape.
The last transition reports exactly its Boolean timeout convention. -/
namespace PhysicalPnp.FixedSearch.TimedGuest

open Program
open private read_bound from PhysicalPnp.FixedSearchTableSpace

abbrev Alphabet (i : ℕ) := Fin (i+5)
abbrev Live (i u : ℕ) := Fin (u+1) × Alphabet i

def clip (i v : ℕ) : Alphabet i := ⟨min v (i+4), by omega⟩

private theorem clip_val (hv : v ≤ i+4) : (clip i v).val=v := Nat.min_eq_left hv

/-- A halted guest retains its tape for the remaining scheduled slots. -/
def command (tab : Table) (pc sym : ℕ) : Instruction :=
  if pc<2 then ⟨.stay,pc,sym⟩ else lookup tab (pc-2) sym

private theorem logical_step (tab : Table) (x : Word) (s : State) :
    let a := command tab s.pc (readCell x s.pos s.writes)
    let next := step tab x s
    next.pos=s.pos+a.move.offset ∧ next.pc=a.next ∧
    (fun j=>readCell x j next.writes) = Function.update (fun j=>readCell x j s.writes) s.pos a.write := by
  rcases h : s.pc with _|_|q
  · simp [step,command,h,Direction.offset,Function.update_eq_self]
  · simp [step,command,h,Direction.offset,Function.update_eq_self]
  · simp only [step,h,command,show ¬q+2<2 by omega,if_false,show q+1+1-2=q by omega,
      true_and]
    funext j
    by_cases same : j=s.pos <;> simp [readCell,Function.update_apply,same]

def table (i u : ℕ) : ConeLoader.Table (Live i u) (Alphabet i) where
  start := (0,clip i 2)
  input m := clip i (ConeLoader.markIndex m).val
  act q a := if early : q.1.val<u then
    let op := command (catalog i) q.2.val a.val
    ⟨op.move,.inl (⟨q.1.val+1,by omega⟩,clip i op.next),clip i op.write⟩
    else ⟨.stay,.inr (q.2.val==1),a⟩

def frame (i : ℕ) (x : Word) (k : Fin (u+1)) (s : State) : ConeLoader.Frame (Live i u) (Alphabet i) :=
  ⟨s.pos,.inl (k,clip i s.pc),fun j=>clip i (readCell x j s.writes)⟩

private theorem tape_step (i : ℕ) (f : ℤ→ℕ) (p : ℤ) (v : ℕ) :
    Function.update (fun j=>clip i (f j)) p (clip i v) = fun j=>clip i (Function.update f p v j) := by
  funext j
  by_cases h : j=p <;> simp [Function.update_apply,h]

theorem snapshot (i u : ℕ) (x : Word) (k : ℕ) (time : k≤u) :
    (table i u).run ((table i u).initial x) k = frame i x ⟨k,by omega⟩ (run (catalog i) x k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    let s := run (catalog i) x k
    obtain ⟨pc,records⟩ := FixedSearchNativeLookup.fields_run i x k
    have pcBound : s.pc ≤ i+4 := pc
    have sym := read_bound (by omega : 3 ≤ i+4) x s.pos s.writes records
    have ⟨pos,next,tape⟩ := logical_step (catalog i) x s
    rw [ConeLoader.Table.run,ih (by omega)]
    change (table i u).step (frame i x ⟨k,by omega⟩ s) =
      frame i x ⟨k+1,by omega⟩ (step (catalog i) x s)
    simp only [ConeLoader.Table.step,frame,table,show k<u by omega,dif_pos,clip_val pcBound,clip_val sym]
    rw [pos,next,tape_step]
    congr 1
    exact congrArg (fun f j=>clip i (f j)) tape.symm

def machine (i u : ℕ) := (table i u).machine finProdFinEquiv (Equiv.refl (Alphabet i))

/-- The timing parameter and guest code are part of this finite table.
The input word itself is loaded in the ordinary marked layout. -/
theorem native (i u : ℕ) (x : Word) :
    ((machine i u).run ((machine i u).initial x []) (u+1)).control=.halt (answer (catalog i) u x) := by
  apply (table i u).machine_halts
  rw [ConeLoader.Table.run,snapshot i u x u le_rfl]
  simp only [ConeLoader.Table.step,frame,table,Nat.lt_irrefl,dif_neg,clip_val (FixedSearchNativeLookup.fields_run i x u).1]
  rfl

theorem dimensions (i u : ℕ) : (machine i u).extraStates=(u+1)*(i+5) ∧
    (machine i u).workSymbols=i+5 := ⟨rfl,rfl⟩

end PhysicalPnp.FixedSearch.TimedGuest
