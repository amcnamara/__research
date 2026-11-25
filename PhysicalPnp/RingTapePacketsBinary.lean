import PhysicalPnp.RingTapePacketsDigits
import PhysicalPnp.RingTapePacketsRender

/-! The one-head conversion stage consumes a sequence of unary naturals,
writing each complete field in the exact framed binary protocol. Unfinished
terminal runs have no field terminator and produce no additional number. -/
namespace PhysicalPnp.RingTapePackets.Binary
open HistoryWriter HistoryWriter.Stream RingTape

def collectFields (k : ℕ) : Word→Word
  | []=>[]
  | true::s=>collectFields (k+1) s
  | false::s=>field k++collectFields 0 s

def convert := collectFields 0

theorem from_unary (k t : ℕ) (s : Word) :
    collectFields k (List.replicate t true++false::s)=field (k+t)++collectFields 0 s := by
  induction t generalizing k with
  | zero=>simp [collectFields]
  | succ t ih=>simp [List.replicate_succ,collectFields,ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem fields (xs : List ℕ) :
    convert (xs.flatMap (fun k=>List.replicate k true++[false]))=xs.flatMap field := by
  induction xs with
  | nil=>rfl
  | cons k ks ih=>
    simp only [convert,List.flatMap_cons,List.append_assoc,List.singleton_append,from_unary,Nat.zero_add] at *
    rw [ih]

def collect : Program Reg := branch .input (fun v=>decide (v.raw=.bit true))
  (inc .key) (seq printKey (clear .key))

def program : Program Reg := forInput .input collect (by decide)

private theorem stays_input (x : Word) (b : Bank Reg) :
    (collect.run x b).reg .input=b.reg .input := collect.keeps x b .input (by decide)

private theorem consumed (pre s : Word) (b : Bank Reg) (at_:b.reg .input=pre.length)
    (small:b.reg .key≤pre.length) :
    (passes .input (collect.run (pre++s)) s.length b).out=b.out++collectFields (b.reg .key) s := by
  induction s generalizing pre b with
  | nil=>simp [passes,collectFields]
  | cons v s ih=>
    let x:=pre++v::s
    let c:=collect.run x b
    let d:=Stream.set c .input (c.reg .input+1)
    have step : (view x b .input).raw=.bit v := by
      change layout x [] (b.reg .input)=.bit v
      rw [at_];exact Native.mark_bit pre s v
    have name : c.reg .key = if v then b.reg .key+1 else 0 := by
      cases v <;> simp [c,collect,branch,step,inc,seq,clear,Stream.set]
    have word : c.out=if v then b.out else b.out++field (b.reg .key) := by
      cases v <;> simp [c,collect,branch,step,inc,seq,clear,Stream.set,printKey_output,
        show b.reg .key≤x.length by dsimp only [x];rw [List.length_append];omega]
    have here : d.reg .input=(pre++[v]).length := by
      simp [d,c,Stream.set,stays_input,at_]
    have old : d.reg .key=c.reg .key := by simp [d,Stream.set]
    have localBound : d.reg .key≤(pre++[v]).length := by
      rw [old,name];simp;cases v <;> simp_all
    have rest:=ih (pre++[v]) d here localBound
    rw [show (pre++[v])++s=x by simp [x,List.append_assoc],old] at rest
    change (passes Reg.input (collect.run x) s.length d).out=_
    rw [rest]
    change c.out++collectFields (c.reg .key) s=_
    rw [name,word]
    cases v <;> simp [collectFields,List.append_assoc]

theorem program_value (x : Word) : (program.run x (zero Reg)).out=convert x := by
  let b:=Stream.set (zero Reg) Reg.input 0
  have h:=consumed [] x b (by rfl) (by decide)
  exact h

theorem writes : MachineReduction.Writes convert := by
  have same : (fun x=>(program.run x (zero Reg)).out)=convert := funext program_value
  exact same ▸ RingTape.writes program

end PhysicalPnp.RingTapePackets.Binary
