import PhysicalPnp.ShellEdgeClasses

/-! A fixed local machine rule with one driven site. A new raw mark changes
the headless tape symbol at its first empty station. Once the bus has drained,
a corner command inserts the only head. Other sites receive no mode switch. -/
namespace PhysicalPnp.ShellEdgeSimulation.Port

structure Command where
  input : Option Mark
  start : Bool
deriving DecidableEq, Fintype

abbrev State (M : Machine) := Serial.Cell × Pair M.device

instance (M : Machine) : Fintype (State M) := inferInstanceAs (Fintype (Serial.Cell × (M.Site × M.Site)))

private def passive (M : Machine) (symbol : Option Mark) : Pair M.device :=
  (((.inl (symbol.getD .blank),none),false),((.inl .blank,none),false))

private def insertHead (M : Machine) (s : Pair M.device) : Pair M.device :=
  (((s.1.1.1,some (.live 0)),s.1.2),s.2)

/-- The ordinary simulation rule runs even during loading. It is quiescent
on arbitrary headless symbol rows. Only a changed resident mark overwrites
that site's tape. Its source command is inspected at the corner. -/
def step (M : Machine) (d m : ℕ) (cmd : Command) (row : Site d m→State M) (p : Site d m) : State M :=
  let before:=(row p).1.1
  let bus:=Serial.step d m cmd.input (fun q=>(row q).1) p
  let after:=bus.1
  let tape:=if before=after then
      ShellEdgeSimulation.step M.device d m (fun q=>(row q).2) p
    else passive M after
  (bus,if p=reporter d m ∧ cmd.start=true then insertHead M tape else tape)

theorem local_step (M : Machine) (d m : ℕ) (p : Site d m) (u v : Command) (a b : Site d m→State M)
    (port : p=reporter d m→u=v) (self : a p=b p) (near : ∀q,Adjacent p q→a q=b q) :
    step M d m u a p=step M d m v b p := by
  have bus:=Serial.local_step d m p u.input v.input (fun q=>(a q).1) (fun q=>(b q).1)
    (fun h=>congrArg Command.input (port h)) (congrArg Prod.fst self)
    (fun q h=>congrArg Prod.fst (near q h))
  have sim:=radius_one M.device d m (fun q=>(a q).2) (fun q=>(b q).2) p (congrArg Prod.snd self)
    (fun q h=>congrArg Prod.snd (near q h))
  unfold step
  rw [bus,sim,self]
  by_cases corner : p=reporter d m
  · rw [port corner]
  · simp [corner]

def run (M : Machine) (d m : ℕ) (commands : ℕ→Command) : ℕ→Site d m→State M
  | 0=>fun _=>(Serial.empty,passive M none)
  | t+1=>step M d m (commands t) (run M d m commands t)

private theorem passive_step (M : Machine) (d m : ℕ) (symbols : Site d m→Option Mark)
    (off : ∀p,¬OnEdge p → symbols p=none) (p : Site d m) :
    ShellEdgeSimulation.step M.device d m (fun q=>passive M (symbols q)) p=passive M (symbols p) := by
  by_cases live : OnEdge p
  · rw [←edge_of live,step_edge]
    cases previous (p.val 0) <;> cases following (p.val 0) <;> rfl
  · rw [ShellEdgeSimulation.step,if_neg live,off p live]
    rfl

private theorem off_bus (d m : ℕ) (src : ℕ→Option Mark) (t : ℕ) (p : Site d m) (h : ¬OnEdge p) :
    Serial.run d m src t p=Serial.empty := by
  cases t <;> simp [Serial.run,Serial.step,h]

private def resting (M : Machine) (bus : Site d m→Serial.Cell) (p : Site d m) : State M :=
  (bus p,passive M (bus p).1)

private theorem load_step (M : Machine) (d m : ℕ) (mark : Option Mark) (bus : Site d m→Serial.Cell)
    (off : ∀p,¬OnEdge p→bus p=Serial.empty) :
    step M d m ⟨mark,false⟩ (resting M bus)=resting M (Serial.step d m mark bus) := by
  funext p
  have fixed:=passive_step M d m (fun q=>(bus q).1) (fun q h=>congrArg Prod.fst (off q h)) p
  simp only [step,resting,Bool.false_eq_true,and_false,if_false,fixed]
  split
  · rename_i eq
    rw [eq]
  · rfl

/-- The one start command follows the finite, natural-order frame and enough
silent ticks to flush it. All commands thereafter are silent. -/
def commands (z : List Mark) (loading : ℕ) (t : ℕ) : Command :=
  if t<loading then ⟨z[t]?,false⟩ else ⟨none,decide (t=loading)⟩

private theorem during (M : Machine) (d m : ℕ) (z : List Mark) (loading t : ℕ) (bound : t≤loading) :
    run M d m (commands z loading) t=resting M (Serial.run d m (fun u=>z[u]?) t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    rw [run,ih (by omega),commands,if_pos (by omega),load_step]
    · rfl
    · exact off_bus d m _ t

private def finalBus (d m : ℕ) (z : List Mark) (p : Site d m) : Serial.Cell :=
  if OnEdge p then (z[(p.val 0).val]?,none) else Serial.empty

private theorem final_bus (d m : ℕ) (z : List Mark) (t : ℕ) (enough : 2*z.length≤t) :
    Serial.run d m (fun u=>z[u]?) t=finalBus d m z := by
  funext p
  by_cases live : OnEdge p
  · rw [←edge_of live,Serial.finished d m z t enough]
    simp [finalBus]
  · rw [off_bus _ _ _ _ _ live,finalBus,if_neg live]

private theorem silent (d m : ℕ) (z : List Mark) :
    Serial.step d m none (finalBus d m z)=finalBus d m z := by
  have noSend (q : Site d m) : (finalBus d m z q).2=none := by
    unfold finalBus; split <;> rfl
  funext p
  by_cases live : OnEdge p
  · rw [Serial.step,if_pos live]
    have stable : Serial.relay none (finalBus d m z p)=finalBus d m z p := by
      rw [finalBus,if_pos live]
      cases z[(p.val 0).val]? <;> rfl
    cases previous (p.val 0) with
    | none=>exact stable
    | some j=>
      change Serial.relay (finalBus d m z (edge d m j)).2 _=_
      rw [noSend]
      exact stable
  · simp [Serial.step,finalBus,live]

private theorem with_start (M : Machine) (d m : ℕ) (row : Site d m→State M) (p : Site d m) :
    (step M d m ⟨none,true⟩ row p).2=
      if p=reporter d m then insertHead M (step M d m ⟨none,false⟩ row p).2
      else (step M d m ⟨none,false⟩ row p).2 := by
  by_cases corner : p=reporter d m <;> simp [step,corner]

private theorem initialized (M : Machine) (d m : ℕ) (x w : Word) :
    step M d m ⟨none,true⟩ (resting M (finalBus d m (Serial.frame x w)))=
      fun p=>(finalBus d m (Serial.frame x w) p,load M.device d m (Verification.loadPair M.device x w) p) := by
  let bus:=finalBus d m (Serial.frame x w)
  have still : Serial.step d m none bus=bus := silent ..
  have before := load_step M d m none bus (fun q h=>by simp [bus,finalBus,h])
  rw [still] at before
  funext p
  apply Prod.ext
  · exact congrFun still p
  · rw [with_start]
    change (if p=reporter d m then insertHead M ((step M d m ⟨none,false⟩ (resting M bus) p).2)
      else (step M d m ⟨none,false⟩ (resting M bus) p).2)=_
    rw [before]
    change (if p=reporter d m then insertHead M (passive M (bus p).1) else passive M (bus p).1)=_
    by_cases live : OnEdge p
    · rw [←edge_of live,load_edge]
      let i:=p.val 0
      have home : edge d m i=reporter d m ↔ i.val=0 := by
        constructor
        · intro h
          exact congrArg (fun q : Site d m=>(q.val 0).val) h
        · intro h
          rw [show i=0 from Fin.ext h]; rfl
      have symbol : (bus (edge d m i)).1=(Serial.frame x w)[i.val]? := by simp [bus,finalBus]
      have mark : layout x w (i.val:ℤ)=((Serial.frame x w)[i.val]?).getD .blank := by
        simp [layout,Serial.frame,show ¬((i.val:ℤ)<0) by omega]
      change (if edge d m i=reporter d m then insertHead M (passive M (bus (edge d m i)).1)
        else passive M (bus (edge d m i)).1)=
        (M.device.load (decide (i.val=0)) (layout x w (i.val:ℤ)),M.device.load false .blank)
      simp only [home,symbol,mark]
      by_cases ori : i.val=0 <;> simp [ori,passive,insertHead,Machine.device]
    · have other : p≠reporter d m := fun h=>live (h ▸ on_edge d m 0)
      simp [load,live,bus,finalBus,other,Serial.empty,passive,blank,Machine.device]

private theorem compute_step (M : Machine) (d m : ℕ) (z : List Mark) (tape : Site d m→Pair M.device) :
    step M d m ⟨none,false⟩ (fun p=>(finalBus d m z p,tape p))=
      fun p=>(finalBus d m z p,ShellEdgeSimulation.step M.device d m tape p) := by
  funext p
  simp [step,silent]

theorem computation (M : Machine) (d m : ℕ) (x w : Word) (loading t : ℕ)
    (enough : 2*(Serial.frame x w).length≤loading) :
    run M d m (commands (Serial.frame x w) loading) (loading+1+t)=
      fun p=>(finalBus d m (Serial.frame x w) p,
        ShellEdgeSimulation.run M.device d m (load M.device d m (Verification.loadPair M.device x w)) t p) := by
  induction t with
  | zero=>
    rw [Nat.add_zero,run,during _ _ _ _ _ _ le_rfl,final_bus _ _ _ loading enough,commands,if_neg (lt_irrefl _)]
    simpa only [decide_true,eq_self,ShellEdgeSimulation.run] using initialized M d m x w
  | succ t ih=>
    rw [Nat.add_succ,run,ih,commands,if_neg (by omega)]
    simp only [show loading+1+t≠loading by omega,decide_false]
    exact compute_step ..

theorem native (M : Machine) (d : ℕ) (s p : Polynomial ℕ) (x w : Word) (b : Bool)
    (short : w.length≤s.eval x.length) (halt : (M.run (M.initial x w) (p.eval x.length)).control=.halt b) :
    let n:=x.length
    let m:=(extent s p).eval n
    M.device.read (run M d m (commands (Serial.frame x w) ((Serial.preload s).eval n))
      ((Serial.totalClock s p).eval n) (reporter d m)).2.1=b := by
  dsimp only
  rw [show (Serial.totalClock s p).eval x.length=(Serial.preload s).eval x.length+1+
    (ticks p).eval x.length by simp [Serial.totalClock]]
  rw [computation M d _ x w _ _ (Serial.preload_ready s x w short)]
  exact (Serial.report_eq M.device d _ x w _ _ (Serial.preload_ready s x w short)).symm.trans
    (Serial.native M d s p x w b short halt)

/-- Bounded per-site memory including both loading registers at every tick. -/
theorem alphabet (M : Machine) :
    Fintype.card (State M)=25*(Fintype.card M.Site)^2 := by
  have marks : Fintype.card Mark=4 := by decide
  change Fintype.card (Serial.Cell × (M.Site × M.Site))=25*(Fintype.card M.Site)^2
  simp only [Serial.Cell,Fintype.card_prod,Fintype.card_option,marks,pow_two]

def output (M : Machine) (d m : ℕ) (x w : Word) (loading t : ℕ) : Bool :=
  M.device.read (run M d m (commands (Serial.frame x w) loading) (loading+1+t) (reporter d m)).2.1

theorem output_eq (M : Machine) (d m : ℕ) (x w : Word) (loading t : ℕ)
    (ready : 2*(Serial.frame x w).length≤loading) :
    output M d m x w loading t=report M.device d m x w t := by
  rw [output,computation M d m x w loading t ready]; rfl

def Decision (d : ℕ) (L : Language) : Prop :=
  ∃ (M : Machine) (p : Polynomial ℕ),∀x,
    output M d ((extent 0 p).eval x.length) x [] ((Serial.preload 0).eval x.length)
      ((ticks p).eval x.length)=L x

def VerificationClass (d : ℕ) (L : Language) : Prop :=
  ∃ (M : Machine) (s p : Polynomial ℕ),∀x,L x=true ↔ ∃w : Word,w.length≤s.eval x.length ∧
    output M d ((extent s p).eval x.length) x w ((Serial.preload s).eval x.length)
      ((ticks p).eval x.length)=true

theorem decision_iff (d : ℕ) (L : Language) : Decision d L ↔ InP L := by
  constructor
  · rintro ⟨M,p,h⟩
    apply (ShellEdgeSimulation.decision_iff d L).mp
    exact ⟨M.device,p,fun x=>(output_eq M d _ x [] _ _ (Serial.preload_ready 0 x [] (by simp))).symm.trans (h x)⟩
  · intro h
    obtain ⟨M,p,works⟩:=p_forward d L h
    exact ⟨M,p,fun x=>(output_eq M d _ x [] _ _ (Serial.preload_ready 0 x [] (by simp))).trans (works x)⟩

theorem verification_iff (d : ℕ) (L : Language) : VerificationClass d L ↔ InNP L := by
  constructor
  · rintro ⟨M,s,p,h⟩
    apply (ShellEdgeSimulation.verification_iff d L).mp
    refine ⟨M.device,s,p,fun x=>(h x).trans (exists_congr (fun w=>and_congr_right (fun short=>?_)))⟩
    rw [output_eq M d _ x w _ _ (Serial.preload_ready s x w short)]
  · intro h
    obtain ⟨M,s,p,works⟩:=np_forward d L h
    refine ⟨M,s,p,fun x=>(works x).trans (exists_congr (fun w=>and_congr_right (fun short=>?_)))⟩
    rw [output_eq M d _ x w _ _ (Serial.preload_ready s x w short)]

theorem sat_transfer (d : ℕ) : Decision d HistoryCNF.binarySATLanguage ↔ PEqualsNP :=
  (decision_iff d _).trans HistoryWriter.Reduction.raw_sat_iff

end PhysicalPnp.ShellEdgeSimulation.Port
