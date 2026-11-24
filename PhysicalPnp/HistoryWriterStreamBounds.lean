import PhysicalPnp.HistoryWriterStreamCompose

/-! Loading any finite list of polynomial bounds before a fixed cursor
program. Each bound is added to its named cursor and all temporary unary
cursors return to zero before the client runs. -/
namespace PhysicalPnp.HistoryWriter.Stream.Bounds

open Compose

abbrev Settings (A : Type) := List (A × Polynomial ℕ)

def install [DecidableEq A] (v : Settings A) (n : ℕ) (b : Bank A) : Bank A :=
  v.foldl (fun a s=>set a s.1 (a.reg s.1+s.2.eval n)) b

private structure Backend (A : Type) [DecidableEq A] where
  R : Type
  Q : Type
  [finiteR : Fintype R]
  [decR : DecidableEq R]
  [finiteQ : Fintype Q]
  graph : Graph R Q
  start : Option Q
  addr : A→R
  seed : Bank A→Bank R
  zero_ : seed (zero A)=zero R
  out : ∀b,(seed b).out=b.out
  read : ∀b r,(seed b).reg (addr r)=b.reg r
  update_ : ∀b r v,seed (set b r v)=set (seed b) (addr r) v

private def direct [Fintype A] [DecidableEq A] [Fintype Q] (G : Graph A Q) (start : Option Q) : Backend A where
  R:=A
  Q:=Q
  graph:=G
  start:=start
  addr:=id
  seed:=id
  zero_:=rfl
  out _:=rfl
  read _ _:=rfl
  update_ _ _ _:=rfl

private def before [DecidableEq A] (D : Backend A) (dst : A) (s : ClockProgram.Script (Fin d)) : Backend A :=
  letI:=D.finiteR
  letI:=D.decR
  letI:=D.finiteQ
  { R:=Fin d⊕D.R
    Q:=s.Node⊕D.Q
    graph:=seq (Subroutine.code s.code (D.addr dst)) (widen (Fin d) D.graph) D.start
    start:=toSecond D.start s.start
    addr:=Sum.inr ∘ D.addr
    seed:=fun b=>joined (fun _=>0) (D.seed b)
    zero_:=by rw [D.zero_]; unfold joined zero; congr 1; funext p; cases p <;> rfl
    out:=D.out
    read:=D.read
    update_:=by intro b r v; rw [D.update_]; simp only [joined,set,Sum.update_elim_inr,Function.comp_apply] }

private def Simulates [DecidableEq A] (D : Backend A) (G : Graph A Q) (start : Option Q)
    (settings : Settings A) (cost : Polynomial ℕ) : Prop :=
  letI:=D.decR
  ∀(x : Word) (b c : Bank A) (t : ℕ),
    Path G x start (install settings x.length b) t none c →
    Path D.graph x D.start (D.seed b) (cost.eval x.length+t) none (D.seed c)

private theorem assemble [Fintype A] [DecidableEq A] [Fintype Q] (G : Graph A Q) (start : Option Q)
    (settings : Settings A) : ∃ (D : Backend A) (cost : Polynomial ℕ), Simulates D G start settings cost := by
  induction settings with
  | nil =>
    refine ⟨direct G start,0,?_⟩
    intro x a b t path
    simpa [direct] using path
  | cons item rest ih =>
    rcases item with ⟨dst,p⟩
    obtain ⟨D,cost,hD⟩ := ih
    letI:=D.finiteR
    letI:=D.decR
    letI:=D.finiteQ
    obtain ⟨d,s,loads⟩ := Subroutine.polynomial (D.addr dst) p
    refine ⟨before D dst s,s.ticks+cost,?_⟩
    intro x a b t path
    let k:=a.reg dst+p.eval x.length
    have next := hD x (set a dst k) b t path
    have last := widen_path (T:=Fin d) (fun _=>0) next
    have first:=loads x (D.seed a).out (D.seed a).reg
    have ready : Subroutine.initial (Fin d)
        (Function.update (D.seed a).reg (D.addr dst) ((D.seed a).reg (D.addr dst)+p.eval x.length))
        (D.seed a).out = joined (fun _ : Fin d=>0) (D.seed (set a dst k)) := by
      rw [D.update_,D.read]
      rfl
    rw [ready] at first
    have both:=seq_paths first last
    simpa only [before,Polynomial.eval_add,Nat.add_assoc] using both

/-- The whole polynomial register preamble and the client have a single finite
native control. A client only needs a polynomial source-step proof with the
parameters installed. -/
theorem writes [Fintype A] [DecidableEq A] [Fintype Q] (settings : Settings A)
    (G : Graph A Q) (start : Option Q) (f : Word→Word) (p : Polynomial ℕ)
    (client : ∀x : Word,∃t≤p.eval x.length,∃b,
      Path G x start (install settings x.length (zero A)) t none b ∧ b.out=f x) :
    MachineReduction.Writes f := by
  obtain ⟨D,cost,h⟩:=assemble G start settings
  letI:=D.finiteR
  letI:=D.decR
  letI:=D.finiteQ
  apply Stream.writes D.graph D.start f (cost+p)
  intro x
  obtain ⟨t,bound,b,path,word⟩:=client x
  have compiled := h x (zero A) b t path
  rw [D.zero_] at compiled
  exact ⟨cost.eval x.length+t,by simpa using bound,D.seed b,compiled,(D.out b).trans word⟩

end PhysicalPnp.HistoryWriter.Stream.Bounds
