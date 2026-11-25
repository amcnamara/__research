import PhysicalPnp.RobustGridSamplerNative

/-! An evaluator may halt with arbitrary cursor positions and scratch contents.
The wrapper copies the public address and limit to private registers, tracks
an upper bound on the occupied squares, and clears the private workspace
before returning the one-bit answer. -/
namespace PhysicalPnp.RobustGridSampler.Native.Reset

open ShellCursor

abbrev Private (R : Type) := Unit ⊕ Port R
private def cap : Port (Private R) := .inr (.inl ())
private def wire (r : Port R) : Port (Private R) := .inr (.inr r)
private def project (v : View (Port (Private R)) A) : View (Port R) A :=
  ⟨v.raw,v.work,v.zero,fun r=>v.here (wire r)⟩

inductive Phase (k : ℕ) (Q : Type) where
  | copyIndex | copyLimit | copyCap | call (q : Q) | tick (next_ : Q⊕Bool)
  | wipe (answer : Bool) | home (answer : Bool) (i : Fin (k+1))
  deriving Fintype

private def ready : Q⊕Bool→Phase k Q
  | .inl q=>.call q | .inr b=>.wipe b

private def nextHome (bit : Bool) (i : Fin (k+1)) : Phase k Q⊕Bool :=
  if more:i.val+1<k+1 then .inl (.home bit ⟨i.val+1,more⟩) else .inr bit

def wrap (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q) : Program (Port (Private R)) A (Phase k Q) where
  start:=.copyIndex
  blank:=P.blank
  select
    | .copyIndex=>wire indexPort | .copyLimit=>wire limitPort | .copyCap|.tick _|.wipe _=>cap
    | .call q=>wire (P.select q) | .home _ i=>wire (order i)
  act
    | .copyIndex,v=>if v.here indexPort then ⟨v.work,.stay,.inl .copyLimit⟩ else ⟨v.work,.right,.inl .copyIndex⟩
    | .copyLimit,v=>if v.here limitPort then ⟨v.work,.stay,.inl .copyCap⟩ else ⟨v.work,.right,.inl .copyLimit⟩
    | .copyCap,v=>if v.here limitPort then ⟨v.work,.stay,.inl (.call P.start)⟩ else ⟨v.work,.right,.inl .copyCap⟩
    | .call q,v=>let a:=P.act q (project v);⟨a.write,a.move,.inl (.tick a.next)⟩
    | .tick u,v=>⟨v.work,.right,.inl (ready u)⟩
    | .wipe b,v=>if v.zero then ⟨P.blank,.stay,.inl (.home b 0)⟩ else ⟨P.blank,.left,.inl (.wipe b)⟩
    | .home b i,v=>if v.zero then ⟨v.work,.stay,nextHome b i⟩ else ⟨v.work,.left,.inl (.home b i)⟩

private def pack (j N h : ℕ) (b : Bank (Port R) A) : Bank (Port (Private R)) A :=
  ⟨fun | .inl i=>if i=0 then j else N | .inr (.inl _)=>h | .inr (.inr r)=>b.pos r,b.mem⟩

private theorem stored [DecidableEq R] (j N h : ℕ) (b : Bank (Port R) A) (r : Port R)
    (a : ShellCursor.Action Q A) (next_ : S⊕Bool) :
    store (pack j N h b) (wire r) ⟨a.write,a.move,next_⟩=pack j N h (store b r a) := by
  apply congrArg₂ Bank.mk _ rfl
  funext u
  rcases u with i|(_|s)
  · simp [pack,store,wire,Function.update_of_ne]
  · simp [pack,store,wire,Function.update_of_ne]
  · by_cases eq:s=r
    · subst s;simp [pack,store,wire]
    · simp [pack,store,wire,Function.update_of_ne,eq]

private theorem cap_stored [DecidableEq R] (j N h : ℕ) (b : Bank (Port R) A) (v : A) (dir : Direction) (next_ : S⊕Bool) :
    store (pack j N h b) cap ⟨v,dir,next_⟩=pack j N (advance dir h) ⟨b.pos,Function.update b.mem h v⟩ := by
  apply congrArg₂ Bank.mk _ rfl
  funext u
  rcases u with i|(_|s) <;> simp [pack,store,cap,Function.update_of_ne]

private theorem call_step [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (x : Word) (j N h : ℕ) (q : Q) (b : Bank (Port R) A) :
    step (wrap order P) x [] (.call q) (pack j N h b)=
      (.inl (.tick (step P x [] q b).1),pack j N h (step P x [] q b).2) :=
  Prod.ext rfl (stored j N h b (P.select q) (P.act q (view x [] b (P.select q))) _)

private theorem tick_step [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (x : Word) (j N h : ℕ) (u : Q⊕Bool) (b : Bank (Port R) A) :
    step (wrap order P) x [] (.tick u) (pack j N h b)=(.inl (ready u),pack j N (h+1) b) := by
  refine Prod.ext rfl ?_
  simpa [advance] using cap_stored j N h b (b.mem h) .right (.inl (ready u) : Phase k Q⊕Bool)

private theorem simulate [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (x : Word) (j N : ℕ) {u v : Q⊕Bool} {b c : Bank (Port R) A} {t : ℕ}
    (path : Path P x [] u b t v c) (h : ℕ) :
    Path (wrap order P) x [] (.inl (ready u)) (pack j N h b) (2*t) (.inl (ready v)) (pack j N (h+t) c) := by
  induction path generalizing h with
  | nil=>simp;exact .nil _ _
  | @step q b t v c p ih=>
    have rest:=ih (h+1)
    rw [show 2*(t+1)=2*t+1+1 by omega,show h+(t+1)=h+1+t by omega]
    apply Path.step;simp only [ready];rw [call_step]
    apply Path.step;rw [tick_step];exact rest

private theorem bounded [DecidableEq R] (P : Program (Port R) A Q) (x : Word) {u v : Q⊕Bool}
    {b c : Bank (Port R) A} {t : ℕ} (path : Path P x [] u b t v c) {h : ℕ}
    (positions : ∀r,b.pos r≤h) (outside : ∀l,h<l→b.mem l=P.blank) :
    (∀r,c.pos r≤h+t) ∧ ∀l,h+t<l→c.mem l=P.blank := by
  induction path generalizing h with
  | nil=>exact ⟨positions,outside⟩
  | @step q b t v c p ih=>
    rw [show h+(t+1)=h+1+t by omega]
    apply ih (store_bound b _ _ positions)
    intro l gt
    have ne : l≠b.pos (P.select q):=by have:=positions (P.select q);omega
    simpa [step,store,Function.update_of_ne ne] using outside l (by omega)

private theorem walk [DecidableEq R] (P : Program R A Q) (x : Word) (q : Q) (top : ℕ) (bs : ℕ→Bank R A)
    (finish : Q⊕Bool) (dest : Bank R A)
    (steps : ∀a,a<top→step P x [] q (bs a)=(.inl q,bs (a+1)))
    (end_ : step P x [] q (bs top)=(finish,dest)) : Path P x [] (.inl q) (bs 0) (top+1) finish dest := by
  suffices all_ : ∀left a,a+left=top→Path P x [] (.inl q) (bs a) (left+1) finish dest from all_ top 0 (by simp)
  intro left;induction left with
  | zero=>intro a eq;have same : a=top := by omega
          subst a;apply Path.step;rw [end_];exact .nil _ _
  | succ left ih=>intro a eq;apply Path.step;rw [steps a (by omega)];exact ih (a+1) (by omega)

private inductive Setup where | idx | lim | high

private def Setup.state : Setup→Phase k Q | .idx=>.copyIndex | .lim=>.copyLimit | .high=>.copyCap
private def Setup.after (start : Q) : Setup→Phase k Q | .idx=>.copyLimit | .lim=>.copyCap | .high=>.call start
private def Setup.top (j N : ℕ) : Setup→ℕ | .idx=>j | .lim|.high=>N
private def Setup.config [DecidableEq R] (P : Program (Port R) A Q) (j N a : ℕ) : Setup→Bank (Port (Private R)) A
  | .idx=>pack j N 0 (bank P a 0) | .lim=>pack j N 0 (bank P j a) | .high=>pack j N a (bank P j N)

private theorem setup_step [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (x : Word) (u : Setup) (j N a : ℕ) :
    step (wrap order P) x [] u.state (u.config P j N a)=
      if a=u.top j N then (.inl (u.after P.start),u.config P j N a)
      else (.inl u.state,u.config P j N (a+1)) := by
  cases u <;> simp only [Setup.state,Setup.after,Setup.config,Setup.top] <;>
    split <;> rename_i h <;>
    simp only [step,wrap,view,pack,wire,cap,bank,indexPort,limitPort,Function.update_self,
      Function.update_of_ne (by simp : (Sum.inl (1:Fin 2) : Port R) ≠ Sum.inl 0),
      Fin.isValue,Fin.reduceEq,if_true,if_false,Bool.decide_eq_true,h,store,advance] <;>
    first | rfl | (congr 2;funext u;rcases u with i|(_|r);try rfl)

  all_goals simp [Function.update_apply]
  all_goals rename_i r; rcases r with i|r <;> first | (fin_cases i <;> simp) | simp

private theorem setup [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (x : Word) (j N : ℕ) (u : Setup) :
    Path (wrap order P) x [] (.inl u.state) (u.config P j N 0) (u.top j N+1)
      (.inl (u.after P.start)) (u.config P j N (u.top j N)) := by
  apply walk (wrap order P) x u.state (u.top j N) (fun a=>u.config P j N a)
  · intro a lt;rw [setup_step,if_neg lt.ne]
  · rw [setup_step,if_pos rfl]

private theorem initial_eq [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q) (j N : ℕ) :
    bank (wrap order P) j N=Setup.idx.config P j N 0 := by
  apply congrArg₂ Bank.mk _ rfl
  funext u;rcases u with i|(_|r)
  · fin_cases i <;> simp [Setup.config,pack,bank,indexPort,limitPort]
  · simp [Setup.config,pack,bank,indexPort,limitPort,Function.update_apply]
  · rcases r with i|r
    · fin_cases i <;> simp [Setup.config,pack,bank,indexPort,limitPort]
    · simp [Setup.config,pack,bank,indexPort,limitPort]

private theorem entry [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q) (x : Word) (j N : ℕ) :
    Path (wrap order P) x [] (.inl (wrap order P).start) (bank (wrap order P) j N) ((j+1)+(N+1)+(N+1))
      (.inl (.call P.start)) (pack j N N (bank P j N)) := by
  rw [initial_eq]
  exact ((setup order P x j N .idx).join (setup order P x j N .lim)).join (setup order P x j N .high)

private def remaining (blank : A) (mem : ℕ→A) (h : ℕ) := fun z=>if z≤h then mem z else blank

private theorem erase_succ (blank : A) (mem : ℕ→A) (h : ℕ) :
    Function.update (remaining blank mem (h+1)) (h+1) blank=remaining blank mem h := by
  funext z;by_cases stop:z=h+1
  · subst z;simp [remaining]
  · have same : z≤h+1 ↔ z≤h:=by omega
    simp [Function.update_of_ne stop,remaining,same]

private theorem erase_last (blank : A) (mem : ℕ→A) : Function.update (remaining blank mem 0) 0 blank=fun _=>blank := by
  funext z;by_cases stop:z=0 <;> simp [Function.update_apply,remaining,stop]

private theorem wipe [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q) (x : Word)
    (j N : ℕ) (b : Bank (Port R) A) (bit : Bool) (h : ℕ) :
    Path (wrap order P) x [] (.inl (.wipe bit)) (pack j N h ⟨b.pos,remaining P.blank b.mem h⟩)
      (h+1) (.inl (.home bit 0)) (pack j N 0 ⟨b.pos,fun _=>P.blank⟩) := by
  induction h with
  | zero=>
    apply Path.step
    have eq : step (wrap order P) x [] (.wipe bit) (pack j N 0 ⟨b.pos,remaining P.blank b.mem 0⟩)=
        (.inl (.home bit 0),pack j N 0 ⟨b.pos,fun _=>P.blank⟩) := by
      refine Prod.ext rfl ?_
      simpa only [advance,erase_last] using cap_stored j N 0
        (⟨b.pos,remaining P.blank b.mem 0⟩ : Bank (Port R) A) P.blank .stay (.inl (.home bit 0) : Phase k Q⊕Bool)
    rw [eq];exact .nil _ _
  | succ h ih=>
    apply Path.step
    have eq : step (wrap order P) x [] (.wipe bit) (pack j N (h+1) ⟨b.pos,remaining P.blank b.mem (h+1)⟩)=
        (.inl (.wipe bit),pack j N h ⟨b.pos,remaining P.blank b.mem h⟩) := by
      refine Prod.ext rfl ?_
      simpa only [advance,Nat.add_sub_cancel,erase_succ] using cap_stored j N (h+1)
        (⟨b.pos,remaining P.blank b.mem (h+1)⟩ : Bank (Port R) A) P.blank .left (.inl (.wipe bit) : Phase k Q⊕Bool)
    rw [eq];exact ih

private def setHome (order : Fin (k+1)≃Port R) (b : Port R→ℕ) (cut : ℕ) :=
  fun s=>if (order.symm s).val<cut then 0 else b s

private theorem set_next [DecidableEq R] (order : Fin (k+1)≃Port R) (pos : Port R→ℕ) (i : Fin (k+1)) :
    Function.update (setHome order pos i.val) (order i) 0=setHome order pos (i.val+1) := by
  funext s;by_cases eq:s=order i
  · subst s;simp [setHome]
  · have ne : (order.symm s).val ≠ i.val := fun h=>eq (order.symm_apply_eq.mp (Fin.ext h))
    have same : (order.symm s).val < i.val+1 ↔ (order.symm s).val < i.val:=by omega
    simp [Function.update_of_ne eq,setHome,same]

private def homing [DecidableEq R] (P : Program (Port R) A Q) (order : Fin (k+1)≃Port R)
    (j N : ℕ) (pos : Port R→ℕ) (i : Fin (k+1)) (a : ℕ) :=
  pack j N 0 (⟨Function.update (setHome order pos i.val) (order i) a,fun _=>P.blank⟩ : Bank (Port R) A)

private theorem home_step [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (x : Word) (j N : ℕ) (pos : Port R→ℕ) (i : Fin (k+1)) (bit : Bool) (a : ℕ) :
    step (wrap order P) x [] (.home bit i) (homing P order j N pos i a)=
    (if a=0 then nextHome bit i else .inl (.home bit i),homing P order j N pos i (a-1)) := by
  let b : Bank (Port R) A:=⟨Function.update (setHome order pos i.val) (order i) a,fun _=>P.blank⟩
  let dir : Direction:=if a=0 then .stay else .left
  let out : Phase k Q⊕Bool:=if a=0 then nextHome bit i else .inl (.home bit i)
  have effect : step (wrap order P) x [] (.home bit i) (homing P order j N pos i a)=
      (out, store (pack j N 0 b) (wire (order i)) ⟨P.blank,dir,out⟩) := by
    by_cases hz:a=0 <;> simp [step,wrap,homing,b,view,pack,wire,hz,dir,out]
  rw [effect]
  have put:=stored j N 0 b (order i) (⟨P.blank,dir,.inr false⟩ : ShellCursor.Action Q A) out
  change store (pack j N 0 b) (wire (order i)) ⟨P.blank,dir,out⟩=_ at put
  rw [put]
  refine Prod.ext rfl ?_
  by_cases hz:a=0 <;> simp [homing,store,b,dir,advance,hz,Function.update_idem]

private theorem home [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (x : Word) (j N : ℕ) (pos : Port R→ℕ) (i : Fin (k+1)) (bit : Bool) (a : ℕ) :
    Path (wrap order P) x [] (.inl (.home bit i)) (homing P order j N pos i a) (a+1)
      (nextHome bit i) (pack j N 0 ⟨setHome order pos (i.val+1),fun _=>P.blank⟩) := by
  induction a with
  | zero=>apply Path.step;rw [home_step];simp only [if_true,Nat.zero_sub,homing,set_next];exact .nil _ _
  | succ a ih=>apply Path.step;rw [home_step];simpa using ih

private theorem all_home [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (x : Word) (j N : ℕ) (pos : Port R→ℕ) (bit : Bool) (z : ℕ) (bound : ∀r,pos r≤z) :
    ∀left (i : Fin (k+1)),i.val+left=k+1→∃t≤left*(z+1),
      Path (wrap order P) x [] (.inl (.home bit i)) (pack j N 0 ⟨setHome order pos i.val,fun _=>P.blank⟩)
        t (.inr bit) (pack j N 0 ⟨fun _=>0,fun _=>P.blank⟩) := by
  intro left;induction left with
  | zero=>intro i h;omega
  | succ left ih=>
    intro i h
    have start_ : Function.update (setHome order pos i.val) (order i) (pos (order i))=setHome order pos i.val := by
      have hit : pos (order i)=setHome order pos i.val (order i):=by simp [setHome]
      rw [hit,Function.update_eq_self]
    have hpath:=home order P x j N pos i bit (pos (order i))
    simp only [homing,start_] at hpath
    have row:=bound (order i)
    by_cases more:i.val+1<k+1
    · obtain ⟨t,le_,rest⟩:=ih ⟨i.val+1,more⟩ (by change i.val+1+left=k+1;omega)
      simp only [nextHome,dif_pos more] at hpath
      refine ⟨_,?_,hpath.join rest⟩
      rw [Nat.succ_mul];omega
    · have eq : setHome order pos (i.val+1)=fun _=>0 := by
        funext s;simp [setHome,show (order.symm s).val < i.val+1 by have:= (order.symm s).isLt;omega]
      simp only [nextHome,dif_neg more,eq] at hpath
      refine ⟨_,?_,hpath⟩
      rw [Nat.succ_mul];omega

/-- A point evaluator can return with arbitrary scratch and cursor positions. -/
def Timed [DecidableEq R] (P : Program (Port R) A Q) (count time : Polynomial ℕ)
    (test : (x : Word)→Fin (count.eval x.length)→Bool) : Prop :=
  ∀x i,∃t≤time.eval x.length,∃out,Path P x [] (.inl P.start) (bank P i.val (count.eval x.length)) t (.inr (test x i)) out

/-- Includes copying the index and limit, charging two ticks per simulated
instruction, clearing scratch, and homing every private evaluator register. -/
noncomputable def allowance (k : ℕ) (count time : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.C k+10)*(count+time+1)

theorem clean [DecidableEq R] (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q)
    (count time : Polynomial ℕ) (test : (x : Word)→Fin (count.eval x.length)→Bool)
    (accepted : Timed P count time test) : Clean (wrap order P) count (allowance k count time) test := by
  intro x i
  let N:=count.eval x.length
  obtain ⟨t,le_,b,run⟩:=accepted x i
  have positions : ∀r,(bank P i.val N).pos r≤N := by
    intro r
    by_cases idx:r=indexPort
    · subst r;simp only [bank,Function.update_self];exact i.isLt.le
    · by_cases lim:r=limitPort
      · subst r;simp [bank,idx]
      · simp [bank,idx,lim,Function.update_apply]
  obtain ⟨limited,unchanged⟩:=bounded P x run positions (fun _ _=>rfl)
  have same : remaining P.blank b.mem (N+t)=b.mem := by
    funext z;by_cases low:z≤N+t
    · simp [remaining,low]
    · simp [remaining,low,unchanged z (by omega)]
  have erased:=wipe order P x i.val N b (test x i) (N+t)
  rw [same] at erased
  obtain ⟨h,home_le,homed⟩:=all_home order P x i.val N b.pos (test x i) (N+t) limited (k+1) 0 (by simp)
  simp [setHome] at homed
  have work:=simulate order P x i.val N run N
  have entire:=(((entry order P x i.val N).join work).join erased).join homed
  refine ⟨(i.val+1)+(N+1)+(N+1)+2*t+(N+t+1)+h,?_,?_⟩
  ·
    simp only [allowance,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_ofNat,Polynomial.eval_one]
    change _ ≤ (k+10)*(N+time.eval x.length+1)
    have idx : i.val≤N:=i.isLt.le
    have mono:=Nat.mul_le_mul_left (k+1) (show N+t+1≤N+time.eval x.length+1 by omega)
    nlinarith
  · have end_ : pack i.val N 0 (⟨fun _=>0,fun _=>P.blank⟩ : Bank (Port R) A)=bank (wrap order P) i.val N := by
      rw [initial_eq];apply congrArg (pack i.val N 0);apply congrArg₂ Bank.mk _ rfl
      funext r;simp [bank,Function.update_apply]
    rw [end_] at entire;exact entire

/-- The complete search compiles even when every point computation destroys
its work tape and moves its index and limit registers. Only its single-point
verdict and its clock on blank scratch are contracted. -/
theorem inP [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q] {L : Language}
    (G : Presentation d c L) (order : Fin (k+1)≃Port R) (P : Program (Port R) A Q) (time : Polynomial ℕ)
    (timed : Timed P (levels d G.mesh) time (pointTest d G.mesh G.sample)) : InP L :=
  Native.inP G (wrap order P) _ (clean order P _ _ _ timed)

theorem raw_transfer [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (G : Presentation d c HistoryCNF.binarySATLanguage) (order : Fin (k+1)≃Port R)
    (P : Program (Port R) A Q) (time : Polynomial ℕ)
    (timed : Timed P (levels d G.mesh) time (pointTest d G.mesh G.sample)) : PEqualsNP :=
  HistoryWriter.Reduction.raw_sat_iff.mp (inP G order P time timed)

end PhysicalPnp.RobustGridSampler.Native.Reset
