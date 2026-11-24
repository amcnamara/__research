import PhysicalPnp.HistoryWriterStreamLoops

/-! Renaming return labels composes streaming subprograms. A polynomial
deadline subprogram adds p(n) to a designated unary cursor, using private
scratch cursors and preserving the emitted word and all other public cursors.
The value is then directly available to the streaming order comparisons. -/

namespace PhysicalPnp.HistoryWriter.Stream

def Choice.map (f : A→B) : Choice A→Choice B
  | .stay p=>.stay (f p) | .bump p=>.bump (f p) | .reset p=>.reset (f p)

def Op.map (f : A→B) : Op R A→Op R B
  | .emit v p=>.emit v (f p)
  | .point r act=>.point r (fun v=>(act v).map f)

theorem next_map [DecidableEq R] (x : Word) (b : Bank R) (o : Op R A) (f : A→B) :
    next x b (o.map f)=(f (next x b o).1,(next x b o).2) := by
  cases o with
  | emit=>rfl
  | point r act=>cases h : act (view x b r) <;> simp [next,Op.map,Choice.map,h]

theorem Path.rename [DecidableEq R] {G : Graph R Q} {F : Graph R S} {x : Word}
    (label : Q→S) (target : Option Q→Option S) (entry : ∀q,target (some q)=some (label q))
    (actions : ∀q,F (label q)=(G q).map target) {p q : Option Q} {a b : Bank R} {t : ℕ}
    (path : Path G x p a t q b) : Path F x (target p) a t (target q) b := by
  induction path with
  | nil=>exact .nil _ _
  | @step q a t p b path ih=>
    rw [entry]; apply Path.step
    simpa [actions,next_map] using ih

namespace Subroutine

def code (G : Loops.Source R Q) (dst : A) : Graph (R ⊕ A) Q := fun q=>match G q with
  | .emit p=>.point (.inr dst) (fun _=>.bump p)
  | .count r body done_=>.point (.inl r)
      (fun v=>if v.raw=.delimiter then .reset done_ else .bump body)

def store [DecidableEq A] (dst : A) (public_ : A→ℕ) (out : Word) (b : ClockProgram.Bank R) : Bank (R⊕A) :=
  ⟨Sum.elim b.reg (Function.update public_ dst (public_ dst+b.out)),out⟩

private theorem update_left [DecidableEq R] [DecidableEq A] (dst : A) (pub_ : A→ℕ) (ys : Word)
    (b : ClockProgram.Bank R) (i : R) (v : ℕ) :
    set (store dst pub_ ys b) (.inl i) v =
      store dst pub_ ys {b with reg:=Function.update b.reg i v} := by
  simp only [set,store,Sum.update_elim_inl]

private theorem inc [DecidableEq R] [DecidableEq A] (dst : A) (pub_ : A→ℕ) (ys : Word)
    (b : ClockProgram.Bank R) :
    set (store dst pub_ ys b) (.inr dst) ((store dst pub_ ys b).reg (.inr dst)+1) =
      store dst pub_ ys {b with out:=b.out+1} := by
  simp only [set,store,Sum.update_elim_inr,Sum.elim_inr,Function.update_self,Function.update_idem,Nat.add_assoc]

open private layout_delimiter from PhysicalPnp.UnaryClock

private theorem transition [DecidableEq R] [DecidableEq A] (G : Loops.Source R Q) (dst : A)
    (pub_ : A→ℕ) (ys x : Word) (q : Q) (b : ClockProgram.Bank R) :
    let z:=(G q).exec x.length b
    next x (store dst pub_ ys b) (code G dst q) = (z.1,store dst pub_ ys z.2) := by
  cases op : G q with
  | emit a=>simpa [code,op,next,ClockProgram.Op.exec] using inc dst pub_ ys b
  | count r body done_ =>
    have where_ : (store dst pub_ ys b).reg (.inl r)=b.reg r := rfl
    have delim : layout x [] (b.reg r:ℤ)=.delimiter ↔ b.reg r=x.length := by
      simpa only [Int.natCast_inj] using layout_delimiter x [] (b.reg r:ℤ)
    by_cases at_ : b.reg r=x.length
    · simp only [code,op,next,view,where_,if_pos (delim.mpr at_),ClockProgram.Op.exec,if_pos at_,update_left]
    · simp only [code,op,next,view,where_,if_neg (fun h=>at_ (delim.mp h)),ClockProgram.Op.exec,if_neg at_,update_left]

theorem transfer [DecidableEq R] [DecidableEq A] {G : Loops.Source R Q} (dst : A)
    (pub_ : A→ℕ) (ys x : Word) {p q : Option Q} {a b : ClockProgram.Bank R} {t : ℕ}
    (path : ClockProgram.Path G x.length p a t q b) :
    Path (code G dst) x p (store dst pub_ ys a) t q (store dst pub_ ys b) := by
  induction path with
  | nil=>exact .nil _ _
  | step path ih=>apply Path.step; rw [transition]; exact ih

def initial (private_ : Type) (pub_ : A→ℕ) (ys : Word) : Bank (private_⊕A) :=
  ⟨Sum.elim (fun _=>0) pub_,ys⟩

/-- The verified loop AST and its branch table are fixed once p is chosen.
The output of this subroutine is a cursor value available for later queries. -/
theorem polynomial [DecidableEq A] (dst : A) (p : Polynomial ℕ) :
    ∃d,∃s : ClockProgram.Script (Fin d),∀(x ys : Word) (pub_ : A→ℕ),
      Path (code s.code dst) x s.start (initial (Fin d) pub_ ys) (s.ticks.eval x.length) none
        (initial (Fin d) (Function.update pub_ dst (pub_ dst+p.eval x.length)) ys) := by
  obtain ⟨d,s,safe,value⟩ := ClockProgram.polynomial_script p
  refine ⟨d,s,?_⟩
  intro x ys pub_
  have path := s.executes safe x.length (Loops.empty _) (fun _ _=>rfl)
  rw [value] at path
  simpa only [store,Loops.empty,initial,Nat.zero_add,Nat.add_zero,Function.update_eq_self] using transfer dst pub_ ys x path

end Subroutine
end PhysicalPnp.HistoryWriter.Stream
