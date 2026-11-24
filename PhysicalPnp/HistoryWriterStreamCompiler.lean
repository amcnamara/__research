import PhysicalPnp.HistoryWriterStreamStep
import Mathlib.Data.Fintype.EquivFin

/-! One native single-tape machine for a complete finite streaming program.
A source execution bounded by p(n) compiles to a fresh-output run within
1+(p(n)+1)(2p(n)+2) native transitions, including the final delimiter. -/
namespace PhysicalPnp.HistoryWriter.Stream

open ConeLoader Tape MachineReduction
open private readSymbol from PhysicalPnp.ConeLoaderTable

theorem follows [DecidableEq R] {G : Graph R Q} (start : Option Q) {x : Word}
    {q p : Option Q} {a b : Bank R} {t : ℕ} (path : Path G x q a t p b)
    (h : ℕ) (bound : Bounded a h) :
    ∃u≤t*(2*(h+t)+2), (table G start).run (live (memory x a) 0 (.seek q)) u =
      live (memory x b) 0 (.seek p) ∧ Bounded b (h+t) := by
  induction path generalizing h with
  | nil q a => exact ⟨0,by simp,rfl,by simpa using bound⟩
  | @step q a t p b rest ih =>
    have inc := bounded_next x a (G q) bound
    obtain ⟨u,hu,done,final⟩ := ih (h+1) inc
    let j := at_ a (target G (some q))
    have jb : j≤h := bound _
    refine ⟨(2*j+2)+u,?_,?_,?_⟩
    · have eq : h+(t+1)=h+1+t := by omega
      rw [eq,Nat.add_mul,one_mul]
      omega
    · rw [Table.run_add,instruction,done]
    · simpa [Nat.add_assoc,Nat.add_comm 1 t] using final

noncomputable def clock (p : Polynomial ℕ) := 1+(p+1)*(2*p+2)

noncomputable def compiler [Fintype R] [DecidableEq R] [Fintype Q] (G : Graph R Q) (start : Option Q) : Machine :=
  (table G start).machine (Fintype.equivFin _) (Fintype.equivFin _)

noncomputable def display [Fintype R] [DecidableEq R] [Fintype Q] (G : Graph R Q) (start : Option Q) :
    Symbol (compiler G start).workSymbols→Mark :=
  fun c=>(readSymbol (table G start) (Fintype.equivFin _) c).out

theorem halts [Fintype R] [DecidableEq R] [Fintype Q] (G : Graph R Q) (start : Option Q)
    (x : Word) (b : Bank R) (t : ℕ) (path : Path G x start (zero R) t none b) :
    ∃u≤1+(t+1)*(2*t+2), let M:=compiler G start
      let c:=M.run (M.initial x []) u
      c.control=.halt true ∧ Fresh M (display G start) b.out c := by
  have zero_ : Bounded (zero R) 0 := by intro r; cases r <;> exact le_refl _
  obtain ⟨v,hv,ran,cursors⟩ := follows start path 0 zero_
  simp only [Nat.zero_add] at hv cursors
  have ob : b.out.length≤t := cursors none
  let P:=table G start
  let states:=Fintype.equivFin (Mode Q R)
  let alphabet:=Fintype.equivFin (Cell R)
  have last := finish G start x b
  dsimp only at last
  let u := (1+v)+(2*b.out.length+2)
  have h : P.run (P.initial x) u =
      ⟨0,.inr true,Function.update (memory x b) (b.out.length:ℤ) {(memory x b b.out.length) with out:=.delimiter}⟩ := by
    rw [show u=(1+v)+(2*b.out.length+2) by rfl,Table.run_add,Table.run_add P _ 1 v]
    change P.run (P.run (P.step (P.initial x)) v) _=_
    rw [boot,ran]; exact last.1
  have view := P.view_run states alphabet ((P.machine states alphabet).initial x []) u
  rw [P.view_initial] at view
  refine ⟨u,?_,P.machine_halts states alphabet x u true (congrArg Frame.ctrl h),
    (P.machine_pos states alphabet x u).trans (congrArg Frame.pos h),?_⟩
  · dsimp [u]; rw [Nat.add_mul,one_mul]; omega
  · funext i
    exact (congrArg (fun c=>(Frame.tape c i).out) (view.trans h)).trans (congrFun last.2 i)

/-- The program, its tape alphabet and output display are independent of input length. -/
theorem writes [Fintype R] [DecidableEq R] [Fintype Q] (G : Graph R Q) (start : Option Q)
    (f : Word→Word) (p : Polynomial ℕ)
    (executes : ∀x,∃t≤p.eval x.length,∃b,Path G x start (zero R) t none b ∧ b.out=f x) :
    Writes f := by
  refine ⟨compiler G start,display G start,clock p,rfl,?_⟩
  intro x
  obtain ⟨t,ht,b,run,out⟩ := executes x
  obtain ⟨u,hu,halt,fresh⟩ := halts G start x b t run
  refine ⟨u,hu.trans ?_,true,halt,out ▸ fresh⟩
  simp only [clock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,Polynomial.eval_ofNat]
  gcongr

end PhysicalPnp.HistoryWriter.Stream
