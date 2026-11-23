import PhysicalPnp.BackgroundUnary

/-! The ordinary machine, started on its original public input, embeds instruction for instruction. -/

namespace PhysicalPnp.BackgroundAdvice

private def nativeCtrl {q} : Control q → Fin (q+1) ⊕ Bool
  | .live i => .inl i
  | .halt b => .inr b

def native (M : Machine) : Program (Fin (M.extraStates+1)) (Symbol M.workSymbols) where
  start := 0
  load := .inl
  code q := .work fun _ s =>
    let a := M.transition q s
    ⟨a.move,nativeCtrl a.control,a.write⟩

private def fromNative (M : Machine) (c : M.Config) : Frame (Fin (M.extraStates+1)) (Symbol M.workSymbols) :=
  ⟨c.pos,0,nativeCtrl c.control,c.tape⟩

theorem native_step (M : Machine) (c : M.Config) (a : Medium) :
    (native M).step a (fromNative M c) = fromNative M (M.step c) := by
  rcases c with ⟨p,q,tape⟩
  cases q <;> simp [Program.step,Program.stepWith,fromNative,native,nativeCtrl,Machine.step,
    Machine.action,Direction.offset]

theorem native_run (M : Machine) (x : Word) (a : Medium) (t : ℕ) :
    (native M).run a ((native M).initial x) t = fromNative M (M.run (M.initial x []) t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Program.run,ih,native_step,Machine.run]

theorem uniform_inclusion {L : Language} (h : InP L) : WithBackground L := by
  obtain ⟨M,p,works⟩ := h
  refine ⟨⟨_,_,native M⟩,fun _ => false,p,fun x => ⟨_,le_rfl,?_⟩⟩
  change ((native M).run _ _ _).ctrl = _
  rw [native_run]
  change nativeCtrl (M.run _ _).control = _
  rw [works]
  rfl

private def directTable : ConeLoader.Table Bool (Bool × Mark) where
  start := true
  input m := (false,m)
  act clean cell := match cell.2 with
    | .bit v => ⟨.right,.inl (clean && !v),cell⟩
    | _ => ⟨.stay,.inr (clean && cell.1),cell⟩

private def stateIndex := finTwoEquiv.symm
private def tapeIndex := (finTwoEquiv.symm.prodCongr ConeLoader.markIndex).trans finProdFinEquiv

/-- A native one-head table. Its immutable bit is physically adjacent to the raw input bit. -/
def directMachine : Machine := directTable.machine stateIndex tapeIndex

def directInitial (b : ℕ → Bool) (x : Word) : directMachine.Config :=
  ⟨0,.live 0,fun j => .inr (tapeIndex (b j.toNat,layout x [] j))⟩

private def directFrame (b : ℕ → Bool) (x : Word) (k : ℕ) :
    ConeLoader.Frame Bool (Bool × Mark) :=
  ⟨k,.inl ((x.take k).all (!·)),fun j => (b j.toNat,layout x [] j)⟩

private theorem directView (b : ℕ → Bool) (x : Word) :
    directTable.view stateIndex tapeIndex (directInitial b x) = directFrame b x 0 := by
  change (⟨0,.inl true,fun j => tapeIndex.symm (tapeIndex (b j.toNat,layout x [] j))⟩ :
    ConeLoader.Frame Bool (Bool × Mark)) = ⟨0,.inl true,fun j => (b j.toNat,layout x [] j)⟩
  simp only [Equiv.symm_apply_apply]

private theorem directPrefix (b : ℕ → Bool) (x : Word) (k : ℕ) (h : k ≤ x.length) :
    directTable.run (directFrame b x 0) k = directFrame b x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have lt : k < x.length := by omega
    have bit : layout x [] (k:ℤ) = .bit x[k] := by
      simp [layout,List.getElem?_append_left (show k < (x.map Mark.bit).length by simpa using lt),
        List.getElem?_eq_getElem,lt]
    rw [ConeLoader.Table.run,ih lt.le]
    simp [ConeLoader.Table.step,directFrame,directTable,bit,Direction.offset]
    rw [List.take_succ_eq_append_getElem lt]
    simp only [List.all_append,List.all_cons,List.all_nil,Bool.and_true]

theorem direct_machine_readout (b : ℕ → Bool) (x : Word) :
    (directMachine.run (directInitial b x) (x.length+1)).control = .halt (tally b x) := by
  have endAt : layout x [] (x.length : ℤ) = .delimiter := by
    simp [layout,List.getElem?_append_right (show (x.map Mark.bit).length ≤ x.length by simp)]
  have view := directTable.view_run stateIndex tapeIndex (directInitial b x) (x.length+1)
  rw [directView,ConeLoader.Table.run,directPrefix _ _ _ le_rfl] at view
  have effect : (directTable.view stateIndex tapeIndex
      (directMachine.run (directInitial b x) (x.length+1))).ctrl = .inr (tally b x) := by
    simpa [ConeLoader.Table.step,directFrame,directTable,endAt,tally] using congrArg ConeLoader.Frame.ctrl view
  generalize directMachine.run (directInitial b x) (x.length+1) = final at effect ⊢
  rcases final with ⟨p,q,tape⟩
  cases q with
  | live i => contradiction
  | halt b => exact congrArg Control.halt (Sum.inr.inj effect)

private theorem leaves_symbol (state : Control directMachine.extraStates) (v : Bool × Mark) :
    (directMachine.action state (.inr (tapeIndex v))).write = .inr (tapeIndex v) := by
  cases state with
  | halt b => rfl
  | live q =>
    have idWrite (c : Bool) : (directTable.act c v).write = v := by
      rcases v with ⟨b,m⟩
      cases m <;> rfl
    change Sum.inr (tapeIndex ((directTable.act _ (tapeIndex.symm (tapeIndex v))).write)) = _
    rw [Equiv.symm_apply_apply,idWrite]

theorem native_tape_preserved (b : ℕ → Bool) (x : Word) (t : ℕ) :
    (directMachine.run (directInitial b x) t).tape = (directInitial b x).tape := by
  induction t with
  | zero => rfl
  | succ t ih =>
    let c := directMachine.run (directInitial b x) t
    have atHead : c.tape c.pos = .inr (tapeIndex (b c.pos.toNat,layout x [] c.pos)) := congrFun ih _
    change Function.update c.tape c.pos (directMachine.action c.control (c.tape c.pos)).write = _
    rw [atHead,leaves_symbol,← atHead,Function.update_eq_self]
    exact ih

/-- The native one-head scanner decides this explicit uncomputable tally predicate with
a single fixed read-only binary track in precisely n+1 transition slots. -/
theorem native_halting_tally :
    (∀ x, (directMachine.run (directInitial haltsOnZero x) (x.length+1)).control =
      .halt (tally haltsOnZero x)) ∧ ¬ ComputablePred (fun x => tally haltsOnZero x = true) :=
  ⟨direct_machine_readout _,halting_tally_undecidable⟩

end PhysicalPnp.BackgroundAdvice
