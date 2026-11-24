import PhysicalPnp.ShellEdgeSimulation

/-! One public input port, at the output corner, receives the framed marks
in their ordinary order. Each edge station retains its first arriving mark
and forwards every later arrival by one edge per tick. After a fixed
loading budget a single onsite transfer prepares both simulation tracks. -/
namespace PhysicalPnp.ShellEdgeSimulation.Serial

abbrev Cell := Option Mark × Option Mark

def empty : Cell := (none,none)

def relay (input : Option Mark) (c : Cell) : Cell :=
  if c.1.isSome then (c.1,input) else (input,none)

def step (d m : ℕ) (input : Option Mark) (row : Site d m→Cell) (p : Site d m) : Cell :=
  if OnEdge p then
    let arrival:=match previous (p.val 0) with
      | none=>input
      | some j=>(row (edge d m j)).2
    relay arrival (row p)
  else empty

/-- At every non-corner site the source's current symbol is inaccessible. -/
theorem local_step (d m : ℕ) (p : Site d m) (u v : Option Mark) (a b : Site d m→Cell)
    (port : p=reporter d m→u=v) (self : a p=b p) (near : ∀q,Adjacent p q→a q=b q) :
    step d m u a p=step d m v b p := by
  by_cases live : OnEdge p
  · have base := edge_of live
    simp only [step,if_pos live,self]
    cases h : previous (p.val 0) with
    | none=>
      have zero : (p.val 0).val=0 := by
        by_contra nonzero
        have pos : 0<(p.val 0).val := by omega
        simp [previous,pos] at h
      rw [port (base.symm.trans (congrArg (edge d m) (Fin.ext zero)))]
    | some j=>
      have link:=previous_adjacent d m (p.val 0) j h
      change relay (a (edge d m j)).2 (b p)=relay (b (edge d m j)).2 (b p)
      rw [near (edge d m j) (base ▸ link)]
  · simp [step,live]

def run (d m : ℕ) (src : ℕ→Option Mark) : ℕ→Site d m→Cell
  | 0=>fun _=>empty
  | t+1=>step d m (src t) (run d m src t)

def frame (x w : Word) := x.map Mark.bit ++ [.delimiter] ++ w.map Mark.bit

@[simp] theorem frame_length (x w : Word) : (frame x w).length=x.length+1+w.length := by simp [frame]; omega

private def snapshot (z : List Mark) (t j : ℕ) : Cell :=
  (if 2*j<t then z[j]? else none,if 2*j+1<t then z[t-j-1]? else none)

private def incoming (z : List Mark) (t j : ℕ) :=
  if 2*j≤t then z[t-j]? else none

private theorem relay_snapshot (z : List Mark) (t j : ℕ) :
    relay (incoming z t j) (snapshot z t j)=snapshot z (t+1) j := by
  rcases lt_trichotomy t (2*j) with early|atTime|late
  · simp [relay,incoming,snapshot,show ¬2*j≤t by omega,show ¬2*j<t by omega,
      show ¬2*j<t+1 by omega,show ¬2*j+1<t+1 by omega]
  · subst t
    simp [relay,incoming,snapshot,show 2*j-j=j by omega]
  · have old : 2*j<t := late
    have next : 2*j+1<t+1 := by omega
    have index : t+1-j-1=t-j := by omega
    cases hz : z[j]? with
    | some mark=>simp [relay,incoming,snapshot,old,old.le,next,show 2*j<t+1 by omega,hz,index]
    | none=>
      have bound:=List.getElem?_eq_none_iff.mp hz
      have missing : z[t-j]?=none := List.getElem?_eq_none_iff.mpr (by omega)
      simp [relay,incoming,snapshot,old,old.le,next,show 2*j<t+1 by omega,hz,index,missing]

private theorem incoming_succ (z : List Mark) (t j : ℕ) :
    (snapshot z t j).2=incoming z t (j+1) := by
  have cut : 2*j+1<t ↔ 2*(j+1)≤t := by omega
  simp [snapshot,incoming,cut,Nat.sub_add_eq]

/-- The time and content of every write and every outgoing mark on the bus. -/
theorem pipeline (d m : ℕ) (z : List Mark) (t : ℕ) (i : Fin (m+2)) :
    run d m (fun u=>z[u]?) t (edge d m i)=
      (if 2*i.val<t then z[i.val]? else none,
       if 2*i.val+1<t then z[t-i.val-1]? else none) := by
  change _=snapshot z t i.val
  induction t generalizing i with
  | zero=>simp [run,empty,snapshot]
  | succ t ih=>
    simp only [run,step,on_edge,if_true,coord_edge,ih]
    rw [←relay_snapshot]
    by_cases first : i.val=0
    · simp [previous,first,incoming]
    · have pos : 0<i.val := by omega
      let j : Fin (m+2) := ⟨i.val-1,by omega⟩
      have eq : i.val=j.val+1 := by dsimp [j]; omega
      rw [show previous i=some j from dif_pos pos]
      simp only [ih,incoming_succ,←eq]

/-- At two ticks per framed mark the entire serial bus is quiescent. The
stored data agree with the input even on sites past its end. -/
theorem finished (d m : ℕ) (z : List Mark) (t : ℕ) (enough : 2*z.length≤t) (i : Fin (m+2)) :
    run d m (fun u=>z[u]?) t (edge d m i)=(z[i.val]?,none) := by
  rw [pipeline]
  apply Prod.ext
  · change (if _ then _ else _)=_
    split
    · rfl
    · exact (List.getElem?_eq_none_iff.mpr (by omega : z.length≤i.val)).symm
  · change (if _ then _ else _)=_
    split
    · exact List.getElem?_eq_none_iff.mpr (by omega)
    · rfl

/-- One onsite initialization at the public end of the loading phase. -/
def install (D : LocalDevice) (d m : ℕ) (bus : Site d m→Cell) (p : Site d m) : Pair D :=
  if OnEdge p then (D.load (decide ((p.val 0).val=0)) ((bus p).1.getD .blank),D.load false .blank)
  else blank D

theorem installed (D : LocalDevice) (d m : ℕ) (x w : Word) (t : ℕ)
    (ready : 2*(frame x w).length≤t) :
    install D d m (run d m (fun u=>(frame x w)[u]?) t)=load D d m (Verification.loadPair D x w) := by
  funext p
  by_cases live : OnEdge p
  · rw [←edge_of live,load_edge]
    simp only [install,on_edge,if_true,coord_edge,finished d m (frame x w) t ready]
    have nonnegative : ¬((p.val 0).val:ℤ)<0 := by omega
    simp only [layout,nonnegative,if_false,Int.toNat_natCast,frame]
  · simp [install,load,live]

def report (D : LocalDevice) (d m : ℕ) (x w : Word) (loading compute : ℕ) : Bool :=
  D.read (ShellEdgeSimulation.run D d m
    (install D d m (run d m (fun u=>(frame x w)[u]?) loading)) compute (reporter d m)).1

theorem report_eq (D : LocalDevice) (d m : ℕ) (x w : Word) (loading compute : ℕ)
    (ready : 2*(frame x w).length≤loading) :
    report D d m x w loading compute=ShellEdgeSimulation.report D d m x w compute := by
  rw [report,installed D d m x w loading ready]; rfl

noncomputable def preload (s : Polynomial ℕ) : Polynomial ℕ := 2*(Polynomial.X+1+s)
noncomputable def totalClock (s p : Polynomial ℕ) := preload s+1+ticks p

theorem clock (s p : Polynomial ℕ) (n : ℕ) :
    (totalClock s p).eval n=2*(n+1+s.eval n)+1+((ticks p).eval n) := by
  simp [totalClock,preload]

theorem preload_ready (s : Polynomial ℕ) (x w : Word) (short : w.length≤s.eval x.length) :
    2*(frame x w).length≤(preload s).eval x.length := by
  simp [preload]
  omega

/-- The corner receives one natural-order mark per tick; a globally clocked
onsite transfer costs one additional layer. No input-dependent mark enters
through any other port. -/
theorem native (M : Machine) (d : ℕ) (s p : Polynomial ℕ) (x w : Word) (b : Bool)
    (short : w.length≤s.eval x.length) (halt : (M.run (M.initial x w) (p.eval x.length)).control=.halt b) :
    report M.device d ((extent s p).eval x.length) x w ((preload s).eval x.length) ((ticks p).eval x.length)=b := by
  rw [report_eq _ _ _ _ _ _ _ (preload_ready _ _ _ short)]
  simp only [ticks,Polynomial.eval_add,Polynomial.eval_one]
  apply native_report _ _ _ _ _ _ _ _ halt
  simp [extent,ticks]
  omega

theorem p_forward (d : ℕ) (L : Language) (source : InP L) :
    ∃ (M : Machine) (p : Polynomial ℕ),∀ x,
      report M.device d ((extent 0 p).eval x.length) x [] ((preload 0).eval x.length)
        ((ticks p).eval x.length)=L x := by
  obtain ⟨M,p,works⟩:=source
  exact ⟨M,p,fun x=>native M d 0 p x [] (L x) (by simp) (works x)⟩

theorem np_forward (d : ℕ) (L : Language) (source : InNP L) :
    ∃ (M : Machine) (s p : Polynomial ℕ),∀x, L x=true ↔
      ∃ w : Word,w.length≤s.eval x.length ∧ report M.device d ((extent s p).eval x.length) x w
        ((preload s).eval x.length) ((ticks p).eval x.length)=true := by
  obtain ⟨M,s,p,total,language⟩:=source
  refine ⟨M,s,p,fun x=>(language x).trans (exists_congr (fun w=>and_congr_right (fun short=>?_)))⟩
  obtain ⟨b,halt⟩:=total x w short
  rw [native M d s p x w b short halt,halt]
  simp

end PhysicalPnp.ShellEdgeSimulation.Serial
