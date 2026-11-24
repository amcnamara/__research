import PhysicalPnp.OraclePhysicalMachine
import PhysicalPnp.OracleWriterTape

/-! A native many-one writer followed by one serially addressed oracle call.
The finite transition table is independent of the oracle, the input length
and the polynomial deadline. -/

namespace PhysicalPnp.OracleWriter

open MachineReduction (Fresh Writes)
open OraclePhysical (Oracle Reader)
open OraclePhysical.Native (Code Config Buffer Op unroll tree initial run tick current advance edit)
open private run_halted from PhysicalPnp.OraclePhysicalMachine

private def transfer {q : ℕ} : Control q → Control (q+1)
  | .live i => .live i.castSucc
  | .halt _ => .live (Fin.last (q+1))

/-- The additional state transmits decoded bits left to right. Encountering
the delimiter issues the query directly to its two absorbing answer states. -/
def compiler (E : Machine) (out : Symbol E.workSymbols → Mark) : Code where
  extraStates := E.extraStates+1
  workSymbols := E.workSymbols
  transition state _ _ symbol :=
    Fin.lastCases
      (match out symbol with
       | .bit b => .step false false .right symbol (.push b) (.live (Fin.last (E.extraStates+1)))
       | .delimiter => .ask (.halt false) (.halt true)
       | .blank => .done false)
      (fun i=>let a := E.transition i symbol
              .step false false a.move a.write .keep (transfer a.control))
      state

theorem table_size (E : Machine) (out : Symbol E.workSymbols→Mark) :
    (compiler E out).extraStates=E.extraStates+1 ∧ (compiler E out).workSymbols=E.workSymbols :=
  ⟨rfl,rfl⟩

private def front (E : Machine) (out : Symbol E.workSymbols→Mark) (x : Word) (c : E.Config) :
    Config (compiler E out) := ⟨c.pos,transfer c.control,c.tape,x,[],[]⟩

private def scanning (E : Machine) (out : Symbol E.workSymbols→Mark) (x : Word)
    (tape : ℤ→Symbol E.workSymbols) (k : ℕ) (rev : Word) : Config (compiler E out) :=
  ⟨(k:ℤ),.live (Fin.last (E.extraStates+1)),tape,x,[],rev⟩

private def observation (M : Code) (d : ℕ) (s : Config M) : Reader × (Oracle→Control M.extraStates) :=
  (unroll M d s,fun A=>(run M A d s).control)

def reply (y : Word) : Reader := .ask y (fun b=>.leaf b)

@[simp] theorem reply_trace (y : Word) (A : Oracle) : (reply y).trace A=[(y,A y)] := rfl

@[simp] theorem reply_cost (y : Word) (A : Oracle) : (reply y).cost A=1 := rfl

private theorem writer_step (E : Machine) (out : Symbol E.workSymbols→Mark) (x : Word)
    (c : E.Config) (q : Fin (E.extraStates+1)) (live : c.control=.live q) (d : ℕ) :
    observation (compiler E out) (d+1) (front E out x c) =
      observation (compiler E out) d (front E out x (E.step c)) := by
  rcases c with ⟨p,c,m⟩
  change c=.live q at live
  subst c
  simp [observation,front,unroll,run,tick,current,compiler,transfer,
    advance,edit,Machine.step,Machine.action]

private theorem scan_step (E : Machine) (out : Symbol E.workSymbols→Mark) (x y : Word)
    (m : ℤ→Symbol E.workSymbols) (clean : out∘m=layout y []) (k : ℕ) (small : k<y.length) (d : ℕ) :
    observation (compiler E out) (d+1) (scanning E out x m k (y.take k).reverse) =
      observation (compiler E out) d (scanning E out x m (k+1) (y.take (k+1)).reverse) := by
  have bit := decoded_bit out m y clean k small
  simp [observation,scanning,unroll,run,tick,current,compiler,bit,advance,edit,
    Direction.offset,next_buffer y k small,Function.update_eq_self]

private theorem scan_end (E : Machine) (out : Symbol E.workSymbols→Mark) (x y : Word)
    (m : ℤ→Symbol E.workSymbols) (clean : out∘m=layout y []) (d : ℕ) :
    observation (compiler E out) (d+1) (scanning E out x m y.length y.reverse)=
      (reply y,fun A=>.halt (A y)) := by
  have last := decoded_end out m y clean
  simp only [observation,scanning,unroll,run,tick,current,compiler,Fin.lastCases_last,
    last,List.reverse_reverse,reply,Prod.mk.injEq]
  constructor
  · congr 1
    funext b
    cases b <;> cases d <;> rfl
  · funext A
    cases h : A y <;> simp only [Bool.false_eq_true,if_false,if_true] <;> rw [run_halted _ _ _ _ rfl]

/-- Once the writer has stopped with a fresh output, adding one tick per
output bit and one tick for the reply suffices. Surplus clock is harmless. -/
theorem compiler_runs (E : Machine) (out : Symbol E.workSymbols→Mark) (x y : Word) (u T : ℕ)
    (b : Bool) (endE : (E.run (E.initial x []) u).control=.halt b)
    (fresh : Fresh E out y (E.run (E.initial x []) u)) (room : u+y.length+1≤T) :
    tree (compiler E out) T x []=reply y ∧
    ∀A : Oracle,(run (compiler E out) A T (initial (compiler E out) x [])).control=.halt (A y) := by
  obtain ⟨k,ku,halt,clean,early⟩ := first_fresh E out x y u b endE fresh
  let c := E.run (E.initial x []) k
  let M := compiler E out
  let d := T-(k+y.length+1)
  have clock : T=k+(y.length+(d+1)) := by dsimp [d]; omega
  have initial_eq : initial M x []=front E out x (E.run (E.initial x []) 0) := rfl
  have ready : front E out x c=scanning E out x c.tape 0 (y.take 0).reverse := by
    have ctl : c.control=.halt b := halt
    have pos : c.pos=0 := clean.1
    simp [front,scanning,ctl,pos,transfer]
  have first := silent_prefix (observation M) (fun j=>front E out x (E.run (E.initial x []) j)) k
    (fun j hj=>by obtain ⟨q,hq⟩ := early j hj; exact writer_step E out x _ q hq) (y.length+(d+1))
  have second := silent_prefix (observation M) (fun j=>scanning E out x c.tape j (y.take j).reverse)
    y.length (scan_step E out x y c.tape clean.2) (d+1)
  have result : observation M T (initial M x [])=(reply y,fun A=>.halt (A y)) := by
    rw [clock,initial_eq,first,show front E out x (E.run (E.initial x []) k)=_ from ready,second,
      List.take_length,scan_end E out x y c.tape clean.2]
  exact ⟨congrArg Prod.fst result,fun A=>congrFun (congrArg Prod.snd result) A⟩

/-- A single finite table serves every input and every interpretation of the
oracle. Its full transcript always consists of the requested address and bit. -/
theorem one_query_halts (f : Word→Word) (written : Writes f) :
    ∃ (M : Code) (p : Polynomial ℕ),∀x,tree M (p.eval x.length) x []=reply (f x) ∧
      ∀A : Oracle,(run M A (p.eval x.length) (initial M x [])).control=.halt (A (f x)) := by
  obtain ⟨E,out,p,blank,w⟩ := written
  refine ⟨compiler E out,clock p,fun x=>?_⟩
  obtain ⟨u,hu,b,halt,fresh⟩ := w x
  exact compiler_runs E out x (f x) u _ b halt fresh (clock_fits E out p blank x _ u hu fresh)

theorem one_query (f : Word→Word) (written : Writes f) :
    ∃ (M : Code) (p : Polynomial ℕ),∀x,tree M (p.eval x.length) x []=reply (f x) := by
  obtain ⟨M,p,yes⟩ := one_query_halts f written
  exact ⟨M,p,fun x=>(yes x).1⟩

theorem pullback (f : Word→Word) (written : Writes f) (A : Oracle) :
    OraclePhysical.Native.InP A (A ∘ f) := by
  obtain ⟨M,p,read⟩ := one_query f written
  exact ⟨M,p,fun x=>by rw [read]; rfl⟩

end PhysicalPnp.OracleWriter
