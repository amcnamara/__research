import PhysicalPnp.NativeVerdictWordMachine

/-! A native polynomial-time decider can write its one-bit verdict as a fresh
word. The finite control carries the answer while the head returns to zero;
the visible tape has that bit, a delimiter and blanks everywhere else. -/

namespace PhysicalPnp.NativeVerdictWord

open ConeLoader MachineReduction

private def finished (M : Machine) (w : ℤ→Symbol M.workSymbols) (b : Bool) :
    Frame (Mode M.extraStates) (Cell M.workSymbols) :=
  ⟨0,.inr b,Function.update (mem w) 0 (w 0,.answer b)⟩

private def returning (M : Machine) (w : ℤ→Symbol M.workSymbols) (b s : Bool) (z : ℤ) :
    Frame (Mode M.extraStates) (Cell M.workSymbols) :=
  ⟨z,.inl (.back b s),mem w⟩

private theorem publish (M : Machine) (w : ℤ→Symbol M.workSymbols) (b s : Bool) :
    (table M).step (returning M w b s 0) = finished M w b := by
  simp [returning,Table.step,table,finished,mem,stamp,Direction.offset]

private theorem toward (M : Machine) (w : ℤ→Symbol M.workSymbols) (b s : Bool)
    {z : ℤ} (hz : z≠0) :
    (table M).step (returning M w b s z) =
      returning M w b s (z+(if s then Direction.right else .left).offset) := by
  have away : (mem w z).2 ≠ .home := (stamp_home z).not.mpr hz
  simp only [returning,Table.step,table,if_neg away,Function.update_eq_self]

private theorem run_head (P : Table Q A) (c : Frame Q A) (t : ℕ) :
    P.run c (t+1)=P.run (P.step c) t := by
  simpa only [Nat.one_add,Table.run] using P.run_add c 1 t

private theorem from_right (M : Machine) (w : ℤ→Symbol M.workSymbols) (b : Bool) (n : ℕ) :
    (table M).run (returning M w b false (n:ℤ)) (n+1)=finished M w b := by
  induction n with
  | zero => exact publish M w b false
  | succ n ih =>
    rw [run_head,toward M w b false (by omega)]
    simpa [Direction.offset] using ih

private theorem from_left (M : Machine) (w : ℤ→Symbol M.workSymbols) (b : Bool) (n : ℕ) :
    (table M).run (returning M w b true (-(n:ℤ))) (n+1)=finished M w b := by
  induction n with
  | zero => exact publish M w b true
  | succ n ih =>
    rw [run_head,toward M w b true (by omega)]
    simpa [Direction.offset] using ih

private theorem home (M : Machine) (w : ℤ→Symbol M.workSymbols) (b s : Bool) (z : ℤ)
    (hs : Located s z) :
    (table M).run (returning M w b s z) (z.natAbs+1)=finished M w b := by
  cases z with
  | ofNat n =>
    cases n with
    | zero => exact publish M w b s
    | succ n =>
      have e : s=false := hs.2 (by change 0<((n+1:ℕ):ℤ); omega)
      subst s; exact from_right M w b (n+1)
  | negSucc n =>
    have e : s=true := hs.1 (by omega)
    subst s; exact from_left M w b (n+1)

private theorem displayed (M : Machine) (w : ℤ→Symbol M.workSymbols) (b : Bool) (i : ℤ) :
    observe (((finished M w b).tape i).2)=layout [b] [] i := by
  by_cases hz : i=0
  · subst i; simp [finished,observe,layout]
  by_cases ho : i=1
  · subst i; simp [finished,mem,stamp,observe,layout]
  by_cases neg : i<0
  · simp [finished,Function.update_of_ne hz,mem,stamp,hz,ho,observe,layout,neg]
  have past : ([Mark.bit b,Mark.delimiter] : List Mark).length ≤ i.toNat := by simp; omega
  simp [finished,Function.update_of_ne hz,mem,stamp,hz,ho,observe,layout,neg,List.getElem?_eq_none past]

open private first_halt from PhysicalPnp.MachineReduction

/-- For every stopping time t of the guest, the compiled ordinary machine
returns the same verdict and a fresh singleton word within 2t+3 moves.
The bound charges both setup moves, all simulated moves, the return from an
arbitrary signed head position and the last write at zero. -/
theorem run (M : Machine) (x : Word) (t : ℕ) (b : Bool)
    (stopped : (M.run (M.initial x []) t).control=.halt b) :
    ∃u≤2*t+3, ((machine M).run ((machine M).initial x []) u).control=.halt b ∧
      Fresh (machine M) (output M) [b] ((machine M).run ((machine M).initial x []) u) := by
  obtain ⟨k,hk,same,before⟩ := first_halt M (M.initial x []) t stopped
  let c := M.run (M.initial x []) k
  have halt : c.control=.halt b := (congrArg Machine.Config.control same).trans stopped
  obtain ⟨s,located,setup⟩ := simulation M x k before
  have ready : lifted M s c = returning M c.tape b s c.pos := by
    simp only [lifted,returning,halt,phase]
  let u := (2+k)+(c.pos.natAbs+1)
  have done : (table M).run ((table M).initial x) u=finished M c.tape b := by
    rw [show u=(2+k)+(c.pos.natAbs+1) from rfl,Table.run_add,setup,ready]
    exact home M _ b s c.pos located
  have view := (table M).view_run (modeIndex _) (cellIndex _) ((machine M).initial x []) u
  change (table M).view (modeIndex _) (cellIndex _) ((machine M).run ((machine M).initial x []) u) =
    (table M).run ((table M).initial x) u at view
  refine ⟨u,?_,(table M).machine_halts (modeIndex _) (cellIndex _) x u b (congrArg Frame.ctrl done),
    ((table M).machine_pos (modeIndex _) (cellIndex _) x u).trans (congrArg Frame.pos done),?_⟩
  · have range := M.head_range (M.initial x []) k
    change 0-(k:ℤ) ≤ c.pos ∧ c.pos ≤ 0+(k:ℤ) at range
    have distance : c.pos.natAbs ≤ k := by
      cases z : c.pos with
      | ofNat n => simp [z] at range ⊢; omega
      | negSucc n => simp [z] at range ⊢; omega
    dsimp only [u]; omega
  · funext i
    exact (congrArg (fun f=>observe ((Frame.tape f i).2)) (view.trans done)).trans (displayed M _ b i)

/-- Uniform decision-to-word compilation under the ordinary single-head
model and its fresh-output convention. -/
theorem writes (L : Language) (h : InP L) : Writes (fun x=>[L x]) := by
  obtain ⟨M,p,decides⟩ := h
  refine ⟨machine M,output M,2*p+3,output_input M .blank,?_⟩
  intro x
  obtain ⟨t,within,halt,fresh⟩ := run M x (p.eval x.length) (L x) (decides x)
  exact ⟨t,by simpa using within,L x,halt,fresh⟩

end PhysicalPnp.NativeVerdictWord
