import PhysicalPnp.HistoryWriterStreamCompiler
import PhysicalPnp.UnaryClock

/-! Transfer the existing bounded-loop clock language to bit-valued streams.
Each emission may read one chosen cursor and compare against every cursor,
including the growing output. Reading and then emitting takes at most two
source instructions; nested loops retain their polynomial source clock. -/

namespace PhysicalPnp.HistoryWriter.Stream.Loops

abbrev Source (R Q : Type) := Q→ClockProgram.Op R (Option Q)
abbrev Label (Q : Type) := Q ⊕ (Bool × Option Q)

inductive Atom (R : Type)
  | bit (b : Bool)
  | observe (r : R) (f : View R→Bool)

def liftPC (p : Option Q) : Option (Label Q) := p.map Sum.inl

def code (G : Source R Q) (output : Q→Atom R) : Graph R (Label Q)
  | .inr (b,p) => .emit b (liftPC p)
  | .inl q => match G q with
    | .emit p => match output q with
      | .bit b => .emit b (liftPC p)
      | .observe r f => .point r (fun v=>.stay (some (.inr (f v,p))))
    | .count r body done_ => .point r (fun v=>if v.raw=.delimiter then .reset (liftPC done_) else .bump (liftPC body))

def inspect (x : Word) (b : ClockProgram.Bank R) (r : R) : View R :=
  ⟨layout x [] (b.reg r),fun j=>decide (b.reg r < j.elim b.out b.reg)⟩

def bit (x : Word) (b : ClockProgram.Bank R) : Atom R→Bool
  | .bit v=>v
  | .observe r f=>f (inspect x b r)

def burst (G : Source R Q) (output : Q→Atom R) (x : Word) (q : Q) (b : ClockProgram.Bank R) : Word :=
  match G q with | .emit _=>[bit x b (output q)] | .count ..=>[]

def trace [DecidableEq R] (G : Source R Q) (output : Q→Atom R) (x : Word) :
    ℕ→Option Q→ClockProgram.Bank R→Word
  | 0,_,_ | _+1,none,_=>[]
  | t+1,some q,b=>let (p,c):=(G q).exec x.length b
    burst G output x q b ++ trace G output x t p c

private theorem inspect_eq (x : Word) (b : ClockProgram.Bank R) (ys : Word) (len : ys.length=b.out) (r : R) :
    view x (⟨b.reg,ys⟩ : Bank R) r = inspect x b r := by
  unfold view inspect
  congr 1
  funext j; cases j <;> simp [at_,len]

open private layout_delimiter from PhysicalPnp.UnaryClock

private theorem one [DecidableEq R] (G : Source R Q) (output : Q→Atom R) (x : Word) (q : Q)
    (b : ClockProgram.Bank R) (ys : Word) (size : ys.length=b.out) :
    let z:=(G q).exec x.length b
    let word:=ys++burst G output x q b
    (∃u≤2, Path (code G output) x (liftPC (some q)) ⟨b.reg,ys⟩ u (liftPC z.1) ⟨z.2.reg,word⟩) ∧
      word.length=z.2.out := by
  cases op : G q with
  | emit p =>
    cases label : output q with
    | bit v =>
      simp only [burst,op,label,bit,ClockProgram.Op.exec,List.length_append,List.length_singleton,size,and_true]
      refine ⟨1,by decide,.step ?_⟩
      simpa only [code,op,label,next,push] using (Path.nil (G:=code G output) (x:=x)
        (liftPC p) (⟨b.reg,ys++[v]⟩ : Bank R))
    | observe r f =>
      simp only [burst,op,label,bit,ClockProgram.Op.exec,List.length_append,List.length_singleton,size,and_true]
      refine ⟨2,le_rfl,.step ?_⟩
      simp only [code,op,label,next,inspect_eq x b ys size]
      apply Path.step
      exact .nil _ _
  | count r body done_ =>
    have delim := layout_delimiter x [] (b.reg r)
    simp only [Int.natCast_inj] at delim
    by_cases bound : b.reg r=x.length
    · simp only [ClockProgram.Op.exec,if_pos bound,burst,op,List.append_nil,size,and_true]
      refine ⟨1,by decide,.step ?_⟩
      simp only [code,op,next,view,delim.mpr bound,if_true,set]
      exact .nil _ _
    · simp only [ClockProgram.Op.exec,if_neg bound,burst,op,List.append_nil,size,and_true]
      refine ⟨1,by decide,.step ?_⟩
      simp only [code,op,next,view,if_neg (fun h=>bound (delim.mp h)),set]
      exact .nil _ _

theorem translate [DecidableEq R] {G : Source R Q} (output : Q→Atom R) (x : Word)
    {p q : Option Q} {a b : ClockProgram.Bank R} {t : ℕ}
    (h : ClockProgram.Path G x.length p a t q b) (ys : Word) (len : ys.length=a.out) :
    ∃u≤2*t, Path (code G output) x (liftPC p) ⟨a.reg,ys⟩ u (liftPC q)
      ⟨b.reg,ys++trace G output x t p a⟩ := by
  induction h generalizing ys with
  | nil q a => exact ⟨0,by simp,by simp [trace]; exact .nil _ _⟩
  | @step q a t last b h ih =>
    obtain ⟨⟨v,hv,first⟩,size⟩ := one G output x q a ys len
    obtain ⟨u,hu,rest⟩ := ih _ size
    exact ⟨v+u,by omega,by simpa [trace,List.append_assoc] using first.append rest⟩

def empty (R : Type) : ClockProgram.Bank R := ⟨0,fun _=>0⟩

/-- Polynomial nested loops produce words on the native machine even when
their emitted bits depend on the source symbols and on the current indices. -/
theorem writes [Fintype R] [DecidableEq R] (s : ClockProgram.Script R) (safe : s.Safe) (label : s.Node→Atom R) :
    MachineReduction.Writes (fun x=>trace s.code label x (s.ticks.eval x.length) s.start (empty R)) := by
  apply Stream.writes (code s.code label) (liftPC s.start) _ (2*s.ticks)
  intro x
  have run := s.executes safe x.length (empty R) (fun _ _=>rfl)
  obtain ⟨u,bound,h⟩ := translate label x run [] rfl
  exact ⟨u,by simpa using bound,_,by simpa [liftPC,zero,empty] using h,rfl⟩

end PhysicalPnp.HistoryWriter.Stream.Loops
