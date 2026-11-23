import PhysicalPnp.ConeLoaderTable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! Single-tape many-one reductions. The output may be read through a fixed
finite cell decoding. At return the head is at zero, and every decoded cell
matches the fresh input layout for the next machine. -/
namespace PhysicalPnp.MachineReduction

open ConeLoader

def Fresh (E : Machine) (out : Symbol E.workSymbols → Mark) (y : Word) (c : E.Config) : Prop :=
  c.pos=0 ∧ out ∘ c.tape=layout y []

def Writes (f : Word → Word) : Prop :=
  ∃ (E : Machine) (out : Symbol E.workSymbols → Mark) (p : Polynomial ℕ), out (.inl .blank)=.blank ∧
    ∀ x : Word, ∃ t ≤ p.eval x.length, ∃ b,
      (E.run (E.initial x []) t).control = .halt b ∧ Fresh E out (f x) (E.run (E.initial x []) t)

theorem halted_step (M : Machine) (c : M.Config) {b : Bool} (h : c.control=.halt b) : M.step c=c := by
  cases c with | mk p q tape => change q=.halt b at h; subst q; simp [Machine.step,Machine.action,Direction.offset]

/-- Select the actual first halt from a deadline observation; the entire
halting configuration, including the written output, is unchanged thereafter. -/
private theorem first_halt (M : Machine) (c : M.Config) (t : ℕ) {b : Bool} (h : (M.run c t).control=.halt b) :
    ∃ k ≤ t, M.run c k=M.run c t ∧ ∀ j<k, ∃ i,(M.run c j).control=.live i := by
  induction t generalizing b with
  | zero => exact ⟨0,le_rfl,rfl,by simp⟩
  | succ t ih =>
    cases q : (M.run c t).control with
    | halt a =>
      obtain ⟨k,hk,eq,early⟩ := ih q
      exact ⟨k,hk.trans (Nat.le_succ _),by rw [Machine.run,halted_step M _ q,eq],early⟩
    | live i =>
      refine ⟨t+1,le_rfl,rfl,?_⟩
      intro j hj
      cases r : (M.run c j).control with
      | live i => exact ⟨_,rfl⟩
      | halt a => have bad := M.halt_persists c (show j≤t by omega) r; rw [q] at bad; contradiction

private theorem untouched (E : Machine) (c : E.Config) (t : ℕ) (j : ℤ) (right : c.pos+(t:ℤ)<j) :
    (E.run c t).tape j=c.tape j := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ne : j ≠ (E.run c t).pos := by have := (E.head_range c t).2; omega
    simpa [Machine.run,Machine.step,Function.update_of_ne ne] using ih (by omega)

private theorem delimiter (x : Word) : layout x [] x.length=.delimiter := by
  simp [layout,List.getElem?_append_right (show (x.map Mark.bit).length≤x.length by simp)]

private theorem outside (x : Word) {j : ℕ} (right : x.length<j) : layout x [] j=.blank := by
  have past : (x.map Mark.bit ++ [Mark.delimiter]).length ≤ j := by simp; omega
  simp [layout,List.getElem?_eq_none past]

/-- A separate length bound on the emitted word is unnecessary. Its delimiter
must either have been present initially or have been reached by the head. -/
theorem output_length (E : Machine) (out : Symbol E.workSymbols → Mark) (blank : out (.inl .blank)=.blank)
    (x y : Word) (t : ℕ) (result : Fresh E out y (E.run (E.initial x []) t)) : y.length≤max x.length t := by
  by_contra! h
  have untouched := untouched E (E.initial x []) t y.length (by change 0+(t:ℤ)<_; omega)
  have atEnd := congrFun result.2 (y.length:ℤ)
  change out ((E.run (E.initial x []) t).tape (y.length:ℤ))=layout y [] y.length at atEnd
  rw [untouched,delimiter] at atEnd
  change out (.inl (layout x [] y.length))=.delimiter at atEnd
  rw [outside x (by omega),blank] at atEnd
  contradiction

private abbrev Code (E D : Machine) := Fin (E.extraStates+1) ⊕ Fin (D.extraStates+1)
private abbrev Cell (E D : Machine) := Symbol E.workSymbols ⊕ Symbol D.workSymbols

private def fromE {E D : Machine} : Cell E D → Symbol E.workSymbols := Sum.elim id (fun _ => .inl .blank)
private def fromD {E D : Machine} (out : Symbol E.workSymbols → Mark) : Cell E D → Symbol D.workSymbols :=
  Sum.elim (Sum.inl ∘ out) id

private def firstCode {E D : Machine} : Control E.extraStates → Code E D ⊕ Bool
  | .live q => .inl (.inl q)
  | .halt _ => .inl (.inr 0)

private def secondCode {E D : Machine} : Control D.extraStates → Code E D ⊕ Bool
  | .live q => .inl (.inr q)
  | .halt b => .inr b

def table (E D : Machine) (out : Symbol E.workSymbols → Mark) : Table (Code E D) (Cell E D) where
  start := .inl 0
  input m := .inl (.inl m)
  act
    | .inl q,c =>
      let a := E.transition q (fromE c)
      ⟨a.move,firstCode a.control,.inl a.write⟩
    | .inr q,c =>
      let a := D.transition q (fromD out c)
      ⟨a.move,secondCode a.control,.inr a.write⟩

private def front {E D : Machine} (c : E.Config) : Frame (Code E D) (Cell E D) :=
  ⟨c.pos,firstCode c.control,Sum.inl ∘ c.tape⟩

private theorem map_write (f : A → B) (m : ℤ → A) (p : ℤ) (v : A) :
    f ∘ Function.update m p v = Function.update (f ∘ m) p (f v) := by
  funext i; by_cases hit : i=p <;> simp [Function.comp_def,Function.update_apply,hit]

private theorem front_step (E D : Machine) (out : Symbol E.workSymbols → Mark) (c : E.Config)
    {q} (live : c.control=.live q) :
    (table E D out).step (front c)=front (E.step c) := by
  rcases c with ⟨p,v,m⟩
  change v=.live q at live
  subst v
  simp [front,Table.step,table,Machine.step,Machine.action,firstCode,fromE,map_write]

private theorem front_run (E D : Machine) (out : Symbol E.workSymbols → Mark) (x : Word) (t : ℕ)
    (live : ∀ j<t,∃ i,(E.run (E.initial x []) j).control=.live i) :
    (table E D out).run ((table E D out).initial x) t=front (E.run (E.initial x []) t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨i,hi⟩ := live t (Nat.lt_succ_self _)
    rw [Table.run,ih (fun j hj => live j (by omega)),front_step E D out _ hi]; rfl

private structure Linked {E D : Machine} (out : Symbol E.workSymbols → Mark) (c : Frame (Code E D) (Cell E D))
    (d : D.Config) : Prop where
  position : c.pos=d.pos
  control : c.ctrl=secondCode d.control
  tape : fromD out ∘ c.tape=d.tape

private theorem linked_step (E D : Machine) (out : Symbol E.workSymbols → Mark) {c d} (h : Linked (E:=E) (D:=D) out c d) :
    Linked out ((table E D out).step c) (D.step d) := by
  rcases d with ⟨p,q,m⟩
  rcases c with ⟨r,v,a⟩
  obtain ⟨pos,ctrl,tape⟩ := h
  change r=p at pos
  change v=secondCode q at ctrl
  change fromD out ∘ a=m at tape
  subst r; subst v; subst m
  cases q with
  | halt b =>
    rw [halted_step D _ (b:=b) rfl]
    exact ⟨rfl,rfl,rfl⟩
  | live j =>
    refine ⟨rfl,rfl,?_⟩
    exact map_write (fromD out) a p (.inr (D.transition j (fromD out (a p))).write)

private theorem linked_run (E D : Machine) (out : Symbol E.workSymbols → Mark) {c d} (h : Linked (E:=E) (D:=D) out c d) (t : ℕ) :
    Linked out ((table E D out).run c t) (D.run d t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact linked_step E D out ih

noncomputable def compose (E D : Machine) (out : Symbol E.workSymbols → Mark) : Machine :=
  (table E D out).machine (Fintype.equivFin _) (Fintype.equivFin _)

/-- The transfer to the second state table happens on the encoder's first
halt. The combined run consumes at most the two original step counts. -/
theorem compose_runs (E D : Machine) (out : Symbol E.workSymbols → Mark) (x y : Word) (u v : ℕ) (a b : Bool)
    (endE : (E.run (E.initial x []) u).control=.halt a) (fresh : Fresh E out y (E.run (E.initial x []) u))
    (endD : (D.run (D.initial y []) v).control=.halt b) :
    ∃ t≤u+v,((compose E D out).run ((compose E D out).initial x []) t).control=.halt b := by
  obtain ⟨k,hk,e,early⟩ := first_halt E (E.initial x []) u endE
  have start := front_run E D out x k early
  rw [e] at start
  have ready : Linked (E:=E) (D:=D) out (front (E.run (E.initial x []) u)) (D.initial y []) := by
    refine ⟨fresh.1,?_,?_⟩
    · change firstCode (D:=D) ((E.run (E.initial x []) u).control) = Sum.inl (Sum.inr 0)
      rw [endE]; rfl
    · exact congrArg (fun t : ℤ → Mark => Sum.inl ∘ t) fresh.2
  have done := (linked_run E D out ready v).control
  rw [endD] at done
  refine ⟨k+v,Nat.add_le_add_right hk v,?_⟩
  apply (table E D out).machine_halts
  rw [Table.run_add,start]; exact done

theorem mono (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b h
  induction p using Polynomial.induction_on with
  | C n => simp
  | add p q hp hq => simpa only [Polynomial.eval_add] using Nat.add_le_add hp hq
  | monomial n k ih => simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)

/-- Polynomial-time decision pulls back through a single-head transducer with
a variable stopping time and decoded fresh output. -/
theorem pullback (f : Word → Word) (written : Writes f) {L : Language} (decidableL : InP L) : InP (L ∘ f) := by
  obtain ⟨E,out,p,blank,runE⟩ := written
  obtain ⟨D,d,runD⟩ := decidableL
  refine ⟨compose E D out,p+d.comp (Polynomial.X+p),?_⟩
  intro x
  obtain ⟨u,hu,b,halt,clean⟩ := runE x
  obtain ⟨t,ht,answer⟩ := compose_runs E D out x (f x) u (d.eval (f x).length) b _ halt clean (runD _)
  have len := output_length E out blank x (f x) u clean
  apply (compose E D out).halt_persists _ _ answer
  rw [Polynomial.eval_add,Polynomial.eval_comp,Polynomial.eval_add,Polynomial.eval_X]
  exact ht.trans (Nat.add_le_add hu (mono d (by omega)))

end PhysicalPnp.MachineReduction
