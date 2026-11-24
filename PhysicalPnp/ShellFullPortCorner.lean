import PhysicalPnp.ShellFullPortWave

/-! A single corner command starts the arbitrary full-shell computation. Each
site has two mark registers and a finite three-phase computation cell. The
corner sends the one natural-order frame, waits for the bus to drain, then
sends one start pulse. Other sites start from the nearest-neighbor wave. -/

namespace PhysicalPnp.ShellFullPort.Corner

open ShellSerial
open ShellEdgeSimulation.Serial (frame preload preload_ready)
open Wave (Phase visible transition wave height)

abbrev State (A : Type) := ShellEdgeSimulation.Serial.Cell × Phase A

def blank : State A := (ShellEdgeSimulation.Serial.empty,.waiting)

def step (D : Device (d+2) A) (mark : Option Mark) (start : Bool)
    (row : Site (d+2) m→State A) (p : Site (d+2) m) : State A :=
  (ShellEdgeSimulation.Serial.step d m mark (fun q=>(row q).1) p,
   transition D (walls p.val) (if p=origin (d+1) m then start else false)
     ((row p).1.1.getD .blank) (row p).2 (Wave.inputs (fun q=>(row q).2) p))

def run (D : Device (d+2) A) (m : ℕ) (src : ℕ→Option Mark) (start : ℕ→Bool) :
    ℕ→Site (d+2) m→State A
  | 0=>fun _=>blank
  | t+1=>step D (src t) (start t) (run D m src start t)

theorem same_corner (d m : ℕ) : origin (d+1) m=ShellEdgeSimulation.reporter d m := by
  apply Subtype.ext
  funext i
  cases i using Fin.cases <;> rfl

/-- Only at the corner may either the live mark or the start command affect
a site's update. All other influences are the current and adjacent states. -/
theorem locality (D : Device (d+2) A) (p : Site (d+2) m) (u v : Option Mark) (a b : Bool)
    (x y : Site (d+2) m→State A) (port : p=origin (d+1) m→u=v ∧ a=b)
    (here : x p=y p) (near : ∀q,ShellEdgeSimulation.Adjacent p q→x q=y q) :
    step D u a x p=step D v b y p := by
  have flow := corner_only d m p u v (fun q=>(x q).1) (fun q=>(y q).1)
    (fun h=>(port (h.trans (same_corner d m).symm)).1) (congrArg Prod.fst here)
    (fun q h=>congrArg Prod.fst (near q h))
  have toggle : (if p=origin (d+1) m then a else false)=(if p=origin (d+1) m then b else false) := by
    by_cases atHome : p=origin (d+1) m <;> simp [atHome,(fun h=> (port h).2)]
  have inputs : Wave.inputs (fun q=>(x q).2) p=Wave.inputs (fun q=>(y q).2) p := by
    funext z
    cases h : neighbor p z with
    | none => simp [Wave.inputs,h]
    | some q => simp [Wave.inputs,h,near q ((adjacency p q).mp ⟨z,h⟩)]
  apply Prod.ext
  · exact flow
  · simp only [step,toggle,here,inputs]

theorem bus_state (D : Device (d+2) A) (m : ℕ) (src : ℕ→Option Mark) (start : ℕ→Bool) (t : ℕ) :
    (fun p=>(run D m src start t p).1)=ShellEdgeSimulation.Serial.run d m src t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext p
    exact congrFun (congrArg (ShellEdgeSimulation.Serial.step d m (src t)) ih) p

/-- The entire external control stream contains just the one start signal. -/
def pulse (loading t : ℕ) := decide (t=loading)

theorem pulse_iff (loading t : ℕ) : pulse loading t=true ↔ t=loading := by simp [pulse]

private theorem during (D : Device (d+2) A) (m : ℕ) (src : ℕ→Option Mark) (loading t : ℕ)
    (prior : t≤loading) :
    (fun p=>(run D m src (pulse loading) t p).2)=fun _=>Phase.waiting := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have old:=ih (by omega)
    funext p
    change transition D _ (if _ then pulse loading t else false) _ _ _=_
    rw [show pulse loading t=false by simp [pulse]; omega]
    simp only [ite_self,old,congrFun old p,transition,Wave.idle_inputs,Bool.or_self,Bool.false_eq_true,if_false]

private theorem first (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading : ℕ)
    (ready : 2*(frame x w).length≤loading) :
    (fun p=>(run D m (source x w) (pulse loading) (loading+1) p).2)=
      wave D (load D x w) 0 := by
  have residents := bus_state D m (source x w) (pulse loading) loading
  have waiting := during D m (source x w) loading loading le_rfl
  have loaded := installed D m x w loading ready
  funext p
  have init : D.load (walls p.val)
      (((run D m (source x w) (pulse loading) loading p).1.1).getD .blank)=load D x w p := by
    rw [congrFun residents p]
    exact congrFun loaded p
  change transition D _ (if _ then pulse loading loading else false) _ _ _=_
  rw [congrFun waiting p,waiting]
  simp only [transition,Wave.idle_inputs,Bool.or_false,pulse,decide_true]
  by_cases home : p=origin (d+1) m
  · subst p
    simp [wave,Wave.origin_height,Wave.phaseAt,timeline,init]
  · have nonzero : height p≠0 := mt (Wave.height_zero p).mp home
    simp [home,wave,nonzero]

/-- The complete array at each physical time, for every shell size. The time
origin here is the instant immediately after the single external start pulse. -/
theorem front (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading k : ℕ)
    (ready : 2*(frame x w).length≤loading) :
    (fun p=>(run D m (source x w) (pulse loading) (loading+1+k) p).2)=wave D (load D x w) k := by
  induction k with
  | zero => exact first D m x w loading ready
  | succ k ih =>
    let now:=loading+1+k
    have residents:=bus_state D m (source x w) (pulse loading) now
    have loaded:=installed D m x w now (by dsimp [now]; omega)
    funext p
    have init : D.load (walls p.val)
        (((run D m (source x w) (pulse loading) now p).1.1).getD .blank)=load D x w p := by
      rw [congrFun residents p]
      exact congrFun loaded p
    change transition D _ (if _ then pulse loading now else false) _ _ _=_
    rw [show pulse loading now=false by simp [pulse,now]; omega]
    simp only [ite_self]
    have withFrame:=congrArg (fun v : Site (d+2) m→Phase A => transition D (walls p.val) false
      (((run D m (source x w) (pulse loading) now p).1.1).getD .blank) (v p) (Wave.inputs v p)) ih
    exact withFrame.trans (Wave.advance D _ p k _ init)

/-- Every site eventually starts, and every site attains the exact kth
logical state at a known time. No synchronization signal is broadcast. -/
theorem at_site (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading t : ℕ)
    (ready : 2*(frame x w).length≤loading) (p : Site (d+2) m) :
    (run D m (source x w) (pulse loading) (loading+1+height p+3*t) p).2=
      .first (timeline D (load D x w) t p) := by
  rw [Nat.add_assoc (loading+1) (height p) (3*t),
    congrFun (front D m x w loading (height p+3*t) ready) p]
  simp [wave,Wave.phaseAt]

def output (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading t : ℕ) : Bool :=
  (visible ((run D m (source x w) (pulse loading) (loading+1+3*t) (origin (d+1) m)).2)).any D.read

theorem output_eq (D : Device (d+2) A) (m : ℕ) (x w : Word) (loading t : ℕ)
    (ready : 2*(frame x w).length≤loading) :
    output D m x w loading t=answer D m t x w := by
  have atOrigin := at_site D m x w loading t ready (origin (d+1) m)
  rw [Wave.origin_height,Nat.add_zero] at atOrigin
  simp [output,atOrigin,visible,answer]

noncomputable def clock (s ticks : Polynomial ℕ) : Polynomial ℕ := preload s+1+3*ticks

theorem clock_eq (s ticks : Polynomial ℕ) (n : ℕ) :
    (clock s ticks).eval n=2*(n+1+s.eval n)+1+3*ticks.eval n := by simp [clock,preload]

theorem bounded_output (D : Device (d+2) A) (m : ℕ) (s ticks : Polynomial ℕ) (x w : Word)
    (bound : w.length≤s.eval x.length) :
    output D m x w ((preload s).eval x.length) (ticks.eval x.length)=answer D m (ticks.eval x.length) x w :=
  output_eq _ _ _ _ _ _ (preload_ready _ _ _ bound)

private def phaseEquiv (A : Type) : Phase A ≃ Unit ⊕ (A ⊕ (A ⊕ (A×A))) where
  toFun
    | .waiting=>.inl ()
    | .first a=>.inr (.inl a)
    | .middle a=>.inr (.inr (.inl a))
    | .buffer a b=>.inr (.inr (.inr (a,b)))
  invFun
    | .inl _=>.waiting
    | .inr (.inl a)=>.first a
    | .inr (.inr (.inl a))=>.middle a
    | .inr (.inr (.inr (a,b)))=>.buffer a b
  left_inv a:=by cases a <;> rfl
  right_inv a:=by rcases a with ⟨⟨⟩⟩|a|a|⟨a,b⟩ <;> rfl

theorem alphabet (A : Type) [Fintype A] :
    Fintype.card (State A)=25*(1+2*Fintype.card A+(Fintype.card A)^2) := by
  have marks : Fintype.card Mark=4 := by decide
  simp only [State,ShellEdgeSimulation.Serial.Cell,Fintype.card_prod,Fintype.card_option,marks,
    Fintype.card_congr (phaseEquiv A),Fintype.card_sum,Fintype.card_unit]
  ring

end PhysicalPnp.ShellFullPort.Corner
