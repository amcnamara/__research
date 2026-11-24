import PhysicalPnp.HistoryWriterStreamSubroutine

/-! Typed sequential composition on one native tape. A polynomial endpoint
can be initialized before any client program whose source proof uses that
endpoint as a named boundary. The compiler retains its original raw input. -/
namespace PhysicalPnp.HistoryWriter.Stream.Compose

def toSecond (start : Option S) : Option Q→Option (Q⊕S)
  | none=>start.map Sum.inr
  | some q=>some (.inl q)

def seq (G : Graph R Q) (F : Graph R S) (start : Option S) : Graph R (Q⊕S)
  | .inl q=>(G q).map (toSecond start)
  | .inr s=>(F s).map (Option.map Sum.inr)

theorem seq_paths [DecidableEq R] {G : Graph R Q} {F : Graph R S} {start : Option S} {x : Word}
    {p : Option Q} {q : Option S} {a b c : Bank R} {t u : ℕ}
    (left : Path G x p a t none b) (right : Path F x start b u q c) :
    Path (seq G F start) x (toSecond start p) a (t+u) (q.map Sum.inr) c := by
  have one := left.rename (F:=seq G F start) Sum.inl (toSecond start) (fun _=>rfl) (fun _=>rfl)
  have two := right.rename (F:=seq G F start) Sum.inr (Option.map Sum.inr) (fun _=>rfl) (fun _=>rfl)
  exact one.append two

def widen (T : Type) (G : Graph A Q) : Graph (T⊕A) Q := fun q=>match G q with
  | .emit b next=>.emit b next
  | .point r f=>.point (.inr r) (fun v=>f ⟨v.raw,fun i=>v.right (i.map Sum.inr)⟩)

def joined (scratch : T→ℕ) (b : Bank A) : Bank (T⊕A) := ⟨Sum.elim scratch b.reg,b.out⟩

private theorem joined_view (x : Word) (scratch : T→ℕ) (b : Bank A) (r : A) :
    (⟨(view x (joined scratch b) (.inr r)).raw,
      fun i=>(view x (joined scratch b) (.inr r)).right (i.map Sum.inr)⟩ : View A)=view x b r := by
  unfold view joined
  congr 1; funext j; cases j <;> rfl

private theorem widened_step [DecidableEq T] [DecidableEq A] (G : Graph A Q)
    (scratch : T→ℕ) (x : Word) (q : Q) (b : Bank A) :
    let z:=next x b (G q)
    next x (joined scratch b) (widen T G q)=(z.1,joined scratch z.2) := by
  cases op : G q with
  | emit=>simp [widen,op,next,joined,push]
  | point r f=>
    simp only [widen,op,next,joined_view]
    cases ans : f (view x b r) <;> simp only [set,joined,Sum.elim_inr,Sum.update_elim_inr]

theorem widen_path [DecidableEq A] [DecidableEq T] {G : Graph A Q} {x : Word}
    (scratch : T→ℕ) {p q : Option Q} {a b : Bank A} {t : ℕ} (run : Path G x p a t q b) :
    Path (widen T G) x p (joined scratch a) t q (joined scratch b) := by
  induction run with
  | nil=>exact .nil _ _
  | step run ih=>apply Path.step; rw [widened_step]; exact ih

/-- A client can refer to p(n) by a register on its own finite alphabet.
The public program first computes the bound and then runs the client, with
one polynomial clock on all raw input lengths. -/
theorem with_bound [Fintype A] [DecidableEq A] [Fintype Q] (dst : A) (p : Polynomial ℕ)
    (G : Graph A Q) (start : Option Q) (f : Word→Word) (u : Polynomial ℕ)
    (client : ∀x : Word,∃t≤u.eval x.length,∃b,
      Path G x start ⟨Function.update (fun _=>0) dst (p.eval x.length),[]⟩ t none b ∧ b.out=f x) :
    MachineReduction.Writes f := by
  obtain ⟨d,s,pre⟩ := Subroutine.polynomial dst p
  let code := seq (Subroutine.code s.code dst) (widen (Fin d) G) start
  apply Stream.writes code (toSecond start s.start) f (s.ticks+u)
  intro x
  obtain ⟨t,ht,b,tail,word⟩ := client x
  have first := pre x [] (fun _=>0)
  have last := widen_path (T:=Fin d) (fun _=>0) tail
  have zero_ : Subroutine.initial (Fin d) (fun _ : A=>0) [] = zero _ := by
    unfold Subroutine.initial zero
    congr 1; funext k; cases k <;> rfl
  rw [zero_] at first
  simp only [Nat.zero_add] at first
  refine ⟨s.ticks.eval x.length+t,?_,joined (fun _ : Fin d=>0) b,seq_paths first last,word⟩
  simp only [Polynomial.eval_add]; omega

end PhysicalPnp.HistoryWriter.Stream.Compose
