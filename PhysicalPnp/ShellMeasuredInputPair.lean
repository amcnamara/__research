import PhysicalPnp.ShellMeasuredInput

/-! Two independent private tapes provide actual input-dependent values to
any finite cursor application. The public input and the private certificate
are the original binary tracks for both selectors and for the application. -/
namespace PhysicalPnp.ShellMeasuredInput

open ShellCursor

/-- A per-input certificate about an ordinary machine's halted head
coordinate. Inputs may be unrestricted or satisfy an application promise. -/
def Measures (C : Machine) (x w : Word) (budget value : ℕ) : Prop :=
  ∃ u ≤ budget, ∃ a : Bool, (C.run (C.initial x w) u).control=.halt a ∧
    (C.run (C.initial x w) u).pos=(value:ℤ)

theorem value_le {C : Machine} {x w : Word} {budget value : ℕ} (measures : Measures C x w budget value) :
    value ≤ budget := by
  obtain ⟨u,small,_,_,where_⟩:=measures
  have range:=(C.head_range (C.initial x w) u).2
  rw [where_] at range
  change (value:ℤ) ≤ 0+(u:ℤ) at range
  omega

def two [DecidableEq R] (P : Program R A Q) (sizeReg timeReg : R) (m t : ℕ) : Bank R A :=
  setPosition (setPosition (initial P) sizeReg m) timeReg t

def pairProgram (C T : Machine) (sizeReg timeReg : R) (P : Program R A Q) :=
  program C sizeReg (program T timeReg P)

/-- From entirely blank work memory, the two prefixes plus the actual
application take at most the sum of the two selector deadlines and the
application's own cursor time. -/
theorem pair_path [DecidableEq R] (C T : Machine) (sizeReg timeReg : R) (distinct : timeReg≠sizeReg)
    (P : Program R A Q) (x w : Word) (bC bT m t u : ℕ) (b : Bool) (out : Bank R A)
    (sizeRead : Measures C x w bC m) (timeRead : Measures T x w bT t)
    (path : Path P x w (.inl P.start) (two P sizeReg timeReg m t) u (.inr b) out) :
    ∃ v ≤ bC+bT+u, ∃ finished, Path (pairProgram C T sizeReg timeReg P) x w
      (.inl (pairProgram C T sizeReg timeReg P).start) (initial (pairProgram C T sizeReg timeReg P))
      v (.inr b) finished := by
  let second:=program T timeReg P
  let partialBank:=setPosition (initial P) sizeReg m
  obtain ⟨i,hi,a,stop,coordinate⟩:=sizeRead
  obtain ⟨v,hv,aux,before⟩:=prefix_path C sizeReg second x w (initial second) rfl i m a stop coordinate
  obtain ⟨j,hj,c,halt,value⟩:=timeRead
  have available : partialBank.pos timeReg=0 := by simp [partialBank,setPosition,initial,Function.update_of_ne distinct]
  obtain ⟨v',hv',secondAux,ready⟩:=prefix_path T timeReg P x w partialBank available j t c halt value
  have finish:=body_path T timeReg P x w secondAux path
  have inner:=ready.join finish
  have wrapped:=body_path C sizeReg second x w aux inner
  have start : initial (pairProgram C T sizeReg timeReg P)=overlay (fun _=>empty _) (initial second) := rfl
  have same : setPosition (initial second) sizeReg m=overlay (fun _=>empty _) partialBank := rfl
  rw [same] at before
  have crossed:=before.join wrapped
  exact ⟨v+(v'+u),by omega,_,by rw [start]; exact crossed⟩

/-- One actual tape machine with a polynomial deadline. Both input-dependent
measurements can vary from word to word at a single input length. -/
theorem compile_pair [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (C T : Machine) (sizeReg timeReg : R) (distinct : timeReg≠sizeReg)
    (P : Program R A Q) (pc pt work : Polynomial ℕ) :
    ∃ M : Machine, ∀ (x w : Word) (m t u : ℕ) (b : Bool) (out : Bank R A),
      Measures C x w (pc.eval x.length) m → Measures T x w (pt.eval x.length) t →
      u ≤ work.eval x.length →
      Path P x w (.inl P.start) (two P sizeReg timeReg m t) u (.inr b) out →
      (M.run (M.initial x w) ((ShellCursor.clock (pc+pt+work)).eval x.length)).control=.halt b := by
  let all:=pairProgram C T sizeReg timeReg P
  refine ⟨machine all,?_⟩
  intro x w m t u b out sizeRead timeRead enough path
  obtain ⟨v,bound,done,ran⟩:=pair_path C T sizeReg timeReg distinct P x w _ _ m t u b out sizeRead timeRead path
  have fits : v ≤ (pc+pt+work).eval x.length := by simp [Polynomial.eval_add]; omega
  exact (machine all).halt_persists _ (clock_covers _ fits) (native all ran)

/-- Single measurement, useful when the other parameter is a program
constant or a subsequently computed function of the first value. -/
theorem compile_one [Fintype R] [DecidableEq R] [Fintype A] [Fintype Q]
    (C : Machine) (dst : R) (P : Program R A Q) (pc work : Polynomial ℕ) :
    ∃ M : Machine, ∀ (x w : Word) (m u : ℕ) (b : Bool) (out : Bank R A),
      Measures C x w (pc.eval x.length) m → u ≤ work.eval x.length →
      Path P x w (.inl P.start) (setPosition (initial P) dst m) u (.inr b) out →
      (M.run (M.initial x w) ((ShellCursor.clock (pc+work)).eval x.length)).control=.halt b := by
  let all:=program C dst P
  refine ⟨machine all,?_⟩
  intro x w m u b out measured enough path
  obtain ⟨j,hj,a,halt,value⟩:=measured
  obtain ⟨v,hv,aux,ready⟩:=prefix_path C dst P x w (initial P) rfl j m a halt value
  have done:=ready.join (body_path C dst P x w aux path)
  have eq : initial all=overlay (fun _=>empty _) (initial P) := rfl
  have complete : Path all x w (.inl all.start) (initial all) (v+u) (.inr b) (overlay aux out) := by rw [eq]; exact done
  have fits : v+u ≤ (pc+work).eval x.length := by simp [Polynomial.eval_add]; omega
  exact (machine all).halt_persists _ (clock_covers _ fits) (native all complete)

end PhysicalPnp.ShellMeasuredInput
