import PhysicalPnp.ConeLoaderFold
import PhysicalPnp.Verification
import Mathlib.Data.Fintype.EquivFin

/-! Locate a polynomial deadline once, then read its centered cone on a folded tape. -/

namespace PhysicalPnp.ConeLoader

private abbrev Phase (q v : ℕ) := (Bool ⊕ Unit) ⊕ Fin (q+1) ⊕ Bool × Fin (v+1)

private def phaseIndex (q v : ℕ) : Phase q v ≃ Fin (3+((q+1)+2*(v+1))) :=
  let unit : Unit ≃ Fin 1 := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun _ => Subsingleton.elim _ _⟩
  let marks := (finTwoEquiv.symm.sumCongr unit).trans finSumFinEquiv
  let sweep := (finTwoEquiv.symm.prodCongr (Equiv.refl (Fin (v+1)))).trans finProdFinEquiv
  (marks.sumCongr (((Equiv.refl (Fin (q+1))).sumCongr sweep).trans finSumFinEquiv)).trans finSumFinEquiv

private def clockCtrl {q v : ℕ} : Control q → Phase q v ⊕ Bool
  | .live i => .inl (.inr (.inl i))
  | .halt _ => .inl (.inl (.inl true))

private def sweepCtrl {q v : ℕ} (west : Bool) : Control v → Phase q v ⊕ Bool
  | .live i => .inl (.inr (.inr (west,i)))
  | .halt b => .inr b

private def table (C V : Machine) (load : Bool → Mark → Symbol V.workSymbols) :
    Table (Phase C.extraStates V.extraStates) (Cell C.workSymbols V.workSymbols) where
  start := .inl (.inl false)
  input orig := ⟨orig,false,.inl orig,none,none⟩
  act q c := match q with
    | .inl (.inl false) => ⟨.stay, clockCtrl (.live 0), {c with origin := true}⟩
    | .inr (.inl i) =>
      let a := C.transition i c.clock
      ⟨a.move, clockCtrl a.control, {c with clock := a.write}⟩
    | .inl (.inl true) => ⟨.right, .inl (.inl (.inr ())), c⟩
    | .inl (.inr ()) => ⟨.left, sweepCtrl true (.live 0), c.put false (.inl .delimiter)⟩
    | .inr (.inr (west,i)) =>
      let side := west && !c.origin
      let a := V.transition i (c.atSide load side)
      ⟨foldedMove west c.origin a.move, sweepCtrl (nextWest west c.origin a.move) a.control,
        c.put side a.write⟩

private def timerFrame (C V : Machine) (x w : Word) (c : C.Config) :
    Frame (Phase C.extraStates V.extraStates) (Cell C.workSymbols V.workSymbols) :=
  ⟨c.pos, clockCtrl c.control, fun j => ⟨layout x w j,decide (j=0),c.tape j,none,none⟩⟩

private theorem boot (C V : Machine) (load : Bool → Mark → Symbol V.workSymbols) (x w : Word) :
    (table C V load).step ((table C V load).initialPair x w) = timerFrame C V x w (C.initial x w) := by
  simp only [Table.step, Table.initialPair, table, Function.comp_apply, Direction.offset, add_zero,
    timerFrame, Machine.initial]
  congr 1
  funext i
  by_cases zero : i=0
  · subst i; simp
  · simp [Function.update_of_ne zero, zero, Function.comp_def]

private theorem timer_step (C V : Machine) (load : Bool → Mark → Symbol V.workSymbols) (x w : Word)
    (c : C.Config) (q : Fin (C.extraStates+1)) (live : c.control = .live q) :
    (table C V load).step (timerFrame C V x w c) = timerFrame C V x w (C.step c) := by
  rcases c with ⟨p,s,tape⟩
  change s = .live q at live
  subst s
  simp only [Table.step, timerFrame, clockCtrl, table, Machine.step, Machine.action]
  congr 1
  funext i
  by_cases same : i=p
  · subst i; simp
  · simp [Function.update_of_ne same]

private theorem timer_run (C V : Machine) (load : Bool → Mark → Symbol V.workSymbols) (x w : Word)
    (c : C.Config) (n : ℕ) (prior : ∀ j<n, ∃ q, (C.run c j).control = .live q) :
    (table C V load).run (timerFrame C V x w c) n = timerFrame C V x w (C.run c n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨q,live⟩ := prior n (by omega)
    rw [Table.run, ih (fun j hj => prior j (by omega)), Machine.run, timer_step C V load x w _ q live]

private theorem halt_fixed (M : Machine) (c : M.Config) (b : Bool) (halts : c.control = .halt b) :
    M.step c = c := by
  rcases c with ⟨p,q,a⟩
  change q = .halt b at halts; subst q
  simp [Machine.step, Machine.action, Direction.offset]

private theorem first_halt (M : Machine) (c : M.Config) (u : ℕ) (b : Bool)
    (halt : (M.run c u).control = .halt b) :
    ∃ m ≤ u, M.run c m = M.run c u ∧ ∀ j<m, ∃ q, (M.run c j).control = .live q := by
  let has : ∃ m, (M.run c m).control = .halt b := ⟨u,halt⟩
  let m := Nat.find has
  have hit := Nat.find_spec has
  have le : m ≤ u := Nat.find_min' has halt
  have stay (n : ℕ) : M.run (M.run c m) n = M.run c m := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Machine.run, ih, halt_fixed M _ b hit]
  refine ⟨m,le,?_,?_⟩
  · calc M.run c m = M.run (M.run c m) (u-m) := (stay _).symm
         _ = M.run c (m+(u-m)) := (TapeSweep.run_add ..).symm
         _ = M.run c u := by rw [Nat.add_sub_of_le le]
  · intro j hj
    cases hh : (M.run c j).control with
    | live q => exact ⟨q,rfl⟩
    | halt a =>
      have eq := M.halt_unique _ hh halt
      exact (Nat.find_min has hj (eq ▸ hh)).elim

private abbrev Physical (C V : Machine) :=
  Frame (Phase C.extraStates V.extraStates) (Cell C.workSymbols V.workSymbols)

private structure Matches (C V : Machine) (load : Bool → Mark → Symbol V.workSymbols)
    (real : Physical C V) (sim : V.Config) : Prop where
  pos : real.pos = foldPos sim.pos
  ctrl : ∃ west, SideOK west sim.pos ∧ real.ctrl = sweepCtrl west sim.control
  origin : ∀ j, (real.tape j).origin = decide (j = 0)
  tape : virtualTape load real.tape = sim.tape

private theorem matches_step (C V : Machine) (load : Bool → Mark → Symbol V.workSymbols)
    (real : Physical C V) (sim : V.Config) (h : Matches C V load real sim) :
    Matches C V load ((table C V load).step real) (V.step sim) := by
  obtain ⟨p, ctl, marked, tape⟩ := h
  obtain ⟨west, side, control⟩ := ctl
  cases hs : sim.control with
  | halt b =>
    rw [hs] at control
    rw [halt_fixed V sim b hs]
    have fixed : (table C V load).step real = real := by simp [Table.step, control, sweepCtrl]
    rw [fixed]
    exact ⟨p,⟨west,side,by simpa [hs] using control⟩,marked,tape⟩
  | live q =>
    rw [hs] at control
    let cell := real.tape real.pos
    let a := V.transition q (sim.tape sim.pos)
    have zero : cell.origin = decide (sim.pos=0) := by rw [show cell.origin = _ from marked real.pos,p,zero_flag]
    have neg : (west && !cell.origin) = decide (sim.pos<0) := by rw [zero]; exact effective_side _ _ side
    have letter : cell.atSide load (west && !cell.origin) = sim.tape sim.pos := by
      rw [neg, ← tape]
      change (real.tape real.pos).atSide _ _ = (real.tape (foldPos sim.pos)).atSide _ _
      rw [p]
    have directions := folded_move sim.pos west side a.move
    let physicalNext : Physical C V :=
      ⟨real.pos+(foldedMove west cell.origin a.move).offset,
       sweepCtrl (nextWest west cell.origin a.move) a.control,
       Function.update real.tape real.pos (cell.put (west && !cell.origin) a.write)⟩
    have acted : (table C V load).step real = physicalNext := by
      simp only [Table.step, control, sweepCtrl, table]
      dsimp only [physicalNext, a]
      rw [show (real.tape real.pos).atSide load (west && !(real.tape real.pos).origin) = _ from letter]
      rfl
    rw [acted]
    have vstep : V.step sim = ⟨sim.pos+a.move.offset,a.control,Function.update sim.tape sim.pos a.write⟩ := by
      simp [Machine.step, Machine.action, hs, a]
    rw [vstep]
    refine ⟨?_,⟨nextWest west cell.origin a.move,?_,rfl⟩,?_,?_⟩
    · change real.pos+(foldedMove west cell.origin a.move).offset = _
      rw [p,zero]
      exact directions.1
    · rw [zero]
      exact directions.2
    · intro j
      by_cases same : j=real.pos
      · subst j; simpa [physicalNext,cell] using marked real.pos
      · simpa [physicalNext,Function.update_of_ne same] using marked j
    · change virtualTape load (Function.update real.tape real.pos (cell.put _ a.write)) = _
      rw [neg,show cell = real.tape (foldPos sim.pos) by rw [← p]]
      rw [p,virtual_write,tape]

private theorem matches_run (C V : Machine) (load : Bool → Mark → Symbol V.workSymbols)
    (real : Physical C V) (sim : V.Config) (h : Matches C V load real sim) (n : ℕ) :
    Matches C V load ((table C V load).run real n) (V.run sim n) := by
  induction n with
  | zero => exact h
  | succ n ih => exact matches_step C V load _ _ ih

private def loadSymbol (D : LocalDevice) (e : D.State ≃ Fin k) (origin : Bool) (mark : Mark) : Symbol k :=
  .inr (e (D.load origin mark))

private def seed (D : LocalDevice) (e : D.State ≃ Fin k) (x w : Word) (t : ℕ) :
    (TapeSweep.machine e D.tick D.read).Config :=
  ⟨-(t:ℤ),.live 0,Function.update (fun j => .inr (e (Verification.loadPair D x w j))) ((t:ℤ)+1) (.inl .delimiter)⟩

private theorem segment_row {S : Type} (e : S ≃ Fin k) (line : ℤ → S) (tape : ℤ → Symbol k)
    (p : ℤ) (n : ℕ) (inside : ∀ j : ℕ, j<n → tape (p+j) = .inr (e (line (p+j))))
    (edge : tape (p+n) = .inl .delimiter) : TapeSweep.RowAt e tape true p (segment line p n) := by
  induction n generalizing p with
  | zero => simpa [TapeSweep.RowAt, segment] using edge
  | succ n ih =>
    refine ⟨by simpa using inside 0 (by omega), ?_⟩
    apply ih (p+1)
    · intro j hj
      simpa [add_assoc,add_left_comm,add_comm] using inside (j+1) (by omega)
    · simpa [add_assoc,add_left_comm,add_comm] using edge

private theorem seed_ready (D : LocalDevice) (e : D.State ≃ Fin k) (x w : Word) (t : ℕ) :
    TapeSweep.Ready e D.tick D.read (seed D e x w t) true (TapeSweep.window (Verification.loadPair D x w) 0 true t) := by
  rw [TapeSweep.window_right, zero_sub]
  refine ⟨rfl,segment_row e (Verification.loadPair D x w) _ _ _ ?_ ?_⟩
  · intro j hj
    dsimp only [seed]
    rw [Function.update_of_ne (show -(t:ℤ)+j ≠ (t:ℤ)+1 by omega)]
  · dsimp only [seed]
    rw [show -(t:ℤ)+(2*t+1:ℕ) = (t:ℤ)+1 by omega, Function.update_self]

private theorem fence (C V : Machine) (load : Bool → Mark → Symbol V.workSymbols)
    (a : ℤ → Cell C.workSymbols V.workSymbols) (p : ℤ) :
    (table C V load).run ⟨p,.inl (.inl (.inl true)),a⟩ 2 =
      ⟨p,sweepCtrl true (.live 0),Function.update a (p+1) ((a (p+1)).put false (.inl .delimiter))⟩ := by
  simp [Table.run,Table.step,table,Direction.offset,sweepCtrl]

private theorem setup (C : Machine) (D : LocalDevice) (e : D.State ≃ Fin k)
    (x w : Word) (t : ℕ) (cc : C.Config) (b : Bool) (halt : cc.control = .halt b)
    (clockPos : cc.pos = (t:ℤ)) :
    let V := TapeSweep.machine e D.tick D.read
    Matches C V (loadSymbol D e)
      ((table C V (loadSymbol D e)).run (timerFrame C V x w cc) 2) (seed D e x w t) := by
  let V := TapeSweep.machine e D.tick D.read
  let load := loadSymbol D e
  let a := (timerFrame C V x w cc).tape
  let f : ℤ := (t:ℤ)+1
  have raw : virtualTape load a = fun j => .inr (e (Verification.loadPair D x w j)) := by
    funext j
    by_cases neg : j<0
    · have nz : j ≠ 0 := by omega
      simp [virtualTape,foldPos,neg,Cell.atSide,a,timerFrame,load,loadSymbol,Verification.loadPair,layout,nz]
    · simp [virtualTape,foldPos,neg,Cell.atSide,a,timerFrame,load,loadSymbol,Verification.loadPair]
  have beginAt : timerFrame C V x w cc = ⟨(t:ℤ),.inl (.inl (.inl true)),a⟩ := by
    simp [timerFrame,clockPos,halt,clockCtrl,a]
  change Matches C V load ((table C V load).run (timerFrame C V x w cc) 2) _
  rw [beginAt,fence]
  refine ⟨?_,⟨true,?_,rfl⟩,?_,?_⟩
  · change (t:ℤ) = foldPos (-(t:ℤ))
    unfold foldPos; split_ifs <;> omega
  · change SideOK true (-(t:ℤ))
    intro ne; simp; omega
  · intro j
    by_cases same : j=(t:ℤ)+1
    · subst j; simp [a,timerFrame]
    · simp [Function.update_of_ne same,a,timerFrame]
  · have positive : ¬ f<0 := by dsimp [f]; omega
    have put := virtual_write load a f (.inl .delimiter)
    rw [show foldPos f = f by simp [foldPos, positive], decide_eq_false positive, raw] at put
    exact put

/-- Compile a head-position clock and a finite local device into one actual one-tape machine. -/
def compiler (C : Machine) (D : LocalDevice) (e : D.State ≃ Fin k) : Machine :=
  let V := TapeSweep.machine e D.tick D.read
  (table C V (loadSymbol D e)).machine (phaseIndex C.extraStates V.extraStates) (Cell.index C.workSymbols k)

/-- From the ordinary input layout, setup costs three steps in addition to the clock's first
halting time and the exact cost of all folded sweeps. -/
theorem raw_verifier (C : Machine) (D : LocalDevice) (e : D.State ≃ Fin k)
    (x w : Word) (t u : ℕ) (answer : Bool) (halts : (C.run (C.initial x w) u).control = .halt answer)
    (clockPos : (C.run (C.initial x w) u).pos = (t:ℤ)) :
    ∃ m ≤ u, let M := compiler C D e
      (M.run (M.initial x w) (1+m+2+TapeSweep.steps t)).control = .halt (D.read (evolve D.tick (Verification.loadPair D x w) t 0)) := by
  obtain ⟨m,le,early,prior⟩ := first_halt C (C.initial x w) u answer halts
  let V := TapeSweep.machine e D.tick D.read
  let load := loadSymbol D e
  let P := table C V load
  have ticked : P.run (P.initialPair x w) (1+m) = timerFrame C V x w (C.run (C.initial x w) u) := by
    rw [Table.run_add]
    change P.run (P.step (P.initialPair x w)) m = _
    rw [show P.step (P.initialPair x w) = _ from boot C V load x w,
      timer_run C V load x w (C.initial x w) m prior,early]
  have matchAt := setup C D e x w t (C.run (C.initial x w) u) answer halts clockPos
  have done := matches_run C V load _ _ matchAt (TapeSweep.steps t)
  obtain ⟨west,_,checked⟩ := done.ctrl
  have obs := (TapeSweep.read_cone e D.tick D.read (Verification.loadPair D x w) 0 t (seed D e x w t) true
    (seed_ready D e x w t)).2
  change (V.run (seed D e x w t) (TapeSweep.steps t)).control = .halt (D.read (evolve D.tick (Verification.loadPair D x w) t 0)) at obs
  rw [obs] at checked
  refine ⟨m,le,P.machine_halts_pair _ _ x w _ _ ?_⟩
  rw [Table.run_add P _ (1+m+2) _,Table.run_add P _ (1+m) 2,ticked]
  exact checked

/-- A decision observer is the empty-certificate instance of the paired loader. -/
theorem raw_observer (C : Machine) (D : LocalDevice) (e : D.State ≃ Fin k)
    (x : Word) (t u : ℕ) (answer : Bool) (halts : (C.run (C.initial x []) u).control = .halt answer)
    (clockPos : (C.run (C.initial x []) u).pos = (t:ℤ)) :
    ∃ m ≤ u, let M := compiler C D e
      (M.run (M.initial x []) (1+m+2+TapeSweep.steps t)).control = .halt (D.output x t) :=
  raw_verifier C D e x [] t u answer halts clockPos

/-- Polynomial head-position clocks suffice to compile arbitrary centered local observers. -/
theorem clocked_local_inP (D : LocalDevice) (p : Polynomial ℕ) (deadline : Deadline p) :
    InP (fun x => D.output x (p.eval x.length)) := by
  classical
  obtain ⟨C,b,clock⟩ := deadline
  letI : Fintype D.State := D.finiteState
  let e := Fintype.equivFin D.State
  refine ⟨compiler C D e, 1+b+2+(p+1)*(p+2), fun x => ?_⟩
  obtain ⟨u,ub,a,halts,pos⟩ := clock x
  obtain ⟨m,mu,done⟩ := raw_observer C D e x (p.eval x.length) u a halts pos
  apply (compiler C D e).halt_persists _ _ done
  simp [TapeSweep.steps]
  omega

theorem local_subset_p_of_clocks (clocks : ∀ p : Polynomial ℕ, Deadline p)
    {L : Language} (localMem : InLocalP L) : InP L := by
  obtain ⟨D,p,correct⟩ := localMem
  exact (funext correct) ▸ clocked_local_inP D p (clocks p)

/-- A calibration clock that erases each original bit and the delimiter while locating n+1. -/
def eraserClock : Machine where
  extraStates := 0
  workSymbols := 0
  transition _ sym := match sym with
    | .inl (.bit _) => ⟨.right,.live 0,.inl .blank⟩
    | _ => ⟨.right,.halt false,.inl .blank⟩

private def wiped (x w : Word) (n : ℕ) (j : ℤ) : Symbol 0 :=
  if 0 ≤ j ∧ j < (n:ℤ) then .inl .blank else .inl (layout x w j)

private theorem wipe_next (x w : Word) (n : ℕ) :
    Function.update (wiped x w n) (n:ℤ) (.inl .blank) = wiped x w (n+1) := by
  funext j
  by_cases same : j=(n:ℤ)
  · subst j; simp [wiped,Int.natCast_nonneg]
  · rw [Function.update_of_ne same]
    unfold wiped
    simp only [show (0 ≤ j ∧ j < ((n+1:ℕ):ℤ)) ↔ 0 ≤ j ∧ j < (n:ℤ) by omega]

private theorem eraser_prefix (x w : Word) (n : ℕ) (bound : n ≤ x.length) :
    eraserClock.run (eraserClock.initial x w) n = ⟨(n:ℤ),.live 0,wiped x w n⟩ := by
  induction n with
  | zero =>
    simp only [Machine.run,Machine.initial,Nat.cast_zero,Machine.Config.mk.injEq,true_and]
    funext i
    simp [wiped,show ¬(0 ≤ i ∧ i<0) by omega]
  | succ n ih =>
    have inside : n < (x.map Mark.bit).length := by simpa using bound
    have bit : wiped x w n (n:ℤ) = .inl (.bit x[n]) := by
      simp [wiped,layout,List.append_assoc,not_lt_of_ge (Int.natCast_nonneg n),
        List.getElem?_append_left inside,List.getElem?_eq_getElem inside]
    rw [Machine.run,ih (by omega)]
    simp [Machine.step,Machine.action,bit,eraserClock,Direction.offset,wipe_next]

theorem eraser_pair_result (x w : Word) :
    let c := eraserClock.run (eraserClock.initial x w) (x.length+1)
    c.control = .halt false ∧ c.pos = Int.ofNat (x.length+1) ∧
      ∀ j : ℕ, j ≤ x.length → c.tape j = .inl .blank := by
  have edge : wiped x w x.length (x.length:ℤ) = .inl .delimiter := by
    simp [wiped,layout,List.append_assoc,not_lt_of_ge (Int.natCast_nonneg x.length),
      List.getElem?_append_right (show (x.map Mark.bit).length ≤ x.length by simp)]
  dsimp only
  rw [Machine.run,eraser_prefix x w x.length (by omega)]
  refine ⟨?_,?_,?_⟩
  · simp [Machine.step,Machine.action,eraserClock,edge]
  · simp [Machine.step,Machine.action,eraserClock,edge,Direction.offset]
  · intro j hj
    change Function.update (wiped x w x.length) (x.length:ℤ) _ (j:ℤ) = _
    rw [show (eraserClock.action (.live 0) (wiped x w x.length (x.length:ℤ))).write = .inl .blank by
      simp [Machine.action, eraserClock, edge],wipe_next]
    exact if_pos (show 0 ≤ (j:ℤ) ∧ (j:ℤ) < ((x.length+1:ℕ):ℤ) by omega)

/-- This compiler works from raw input for a deadline beyond the input delimiter even when the
timer destroys its full copy of the input. -/
theorem length_plus_one_pair_deadline : PairDeadline (Polynomial.X+1) := by
  refine ⟨eraserClock,Polynomial.X+1, fun x w => ⟨x.length+1, by simp, false,
    (eraser_pair_result x w).1, ?_⟩⟩
  simpa using (eraser_pair_result x w).2.1

theorem eraser_result (x : Word) :
    let c := eraserClock.run (eraserClock.initial x []) (x.length+1)
    c.control = .halt false ∧ c.pos = Int.ofNat (x.length+1) ∧
      ∀ j : ℕ, j ≤ x.length → c.tape j = .inl .blank :=
  eraser_pair_result x []

theorem length_plus_one_deadline : Deadline (Polynomial.X+1) := length_plus_one_pair_deadline.single

end PhysicalPnp.ConeLoader
