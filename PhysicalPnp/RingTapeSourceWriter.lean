import PhysicalPnp.RingTapeSourceUnary
import PhysicalPnp.RingTapeSourceNormalize
import PhysicalPnp.HistoryWriterComposition

/-! The original head creates a fresh dense source tape for every raw SAT input.
Validation and replacement precede the rank scans. Every fallback, syntax scan,
comparison, cursor repositioning and output bit belongs to a compiled finite program. -/
namespace PhysicalPnp.RingTapeSource.Machine
open HistoryWriter.Stream RingTape BinarySATGrammar

private def emitInput := branch (.ptr .outer) rawHigh (emit true) (emit false)

private theorem emitInput_run (w : Word) (s : Bank Reg) :
    emitInput.run w s=push s (high w (s.reg (.ptr .outer))) := by
  simp only [emitInput,branch,raw_high,emit]
  cases high w (s.reg (.ptr .outer)) <;> rfl

private def emitName := seq emitInput (seq rank (emit false))

private theorem name_out (w : Word) (s : Bank Reg) (zero : s.reg .zero=0) (inside : s.reg (.ptr .outer)<w.length)
    (sgn : signSlot (role w (s.reg (.ptr .outer)))=true) :
    (emitName.run w s).out=s.out++(high w (s.reg (.ptr .outer)) ::
       unary (((events .top w).filterMap Event.key).dedup.idxOf (remaining w (s.reg (.ptr .outer)+1)))) := by
  let u:=push s (high w (s.reg (.ptr .outer)))
  have h:=rank_out w u zero inside sgn
  dsimp only [emitName,seq,emit]
  rw [emitInput_run]
  change (rank.run w u).out++[false]=_
  rw [h]
  simp [u,push,unary,List.append_assoc]

private def emitControl := seq (classify .outer structural) (ifFlag .flag emitInput skip)

private theorem control_out (w : Word) (s : Bank Reg) (zero : s.reg .zero=0) :
    (emitControl.run w s).out=s.out++(if structural (role w (s.reg (.ptr .outer))) then
      [high w (s.reg (.ptr .outer))] else []) := by
  let a := (classify .outer structural).run w s
  have z : a.reg .zero=0 := (class_zero ..).trans zero
  obtain ⟨value,out⟩:=classify_correct .outer structural w s
  change ((ifFlag .flag emitInput skip).run w a).out=_
  rw [ifFlag_run _ _ _ _ _ z,value]
  cases h:structural (role w (s.reg (.ptr .outer))) <;> simp [h,a,emitInput_run,skip,push,out]

def emitEvent := seq (classify .outer signSlot) (ifFlag .flag emitName emitControl)

private theorem event_bits (w : Word) (i : ℕ) :
    let keys:=((events .top w).filterMap Event.key).dedup
    (item .top w i).emit keys=
      if signSlot (role w i) then high w i :: unary (keys.idxOf (remaining w (i+1))) else
      if structural (role w i) then [high w i] else [] := by
  unfold item role
  cases (w.take i).foldl advance .top <;> rfl

theorem emitEvent_out (w : Word) (s : Bank Reg) (zero : s.reg .zero=0) (inside : s.reg (.ptr .outer)<w.length) :
    let keys:=((events .top w).filterMap Event.key).dedup
    (emitEvent.run w s).out=s.out++(item .top w (s.reg (.ptr .outer))).emit keys := by
  let c:=(classify .outer signSlot).run w s
  have z : c.reg .zero=0 := (class_zero ..).trans zero
  obtain ⟨value,out⟩:=classify_correct .outer signSlot w s
  have ptr : c.reg (.ptr .outer)=s.reg (.ptr .outer) := class_ptr .. 
  dsimp only
  rw [event_bits]
  change ((ifFlag .flag emitName emitControl).run w c).out=_
  rw [ifFlag_run _ _ _ _ _ z,value]
  cases h:signSlot (role w (s.reg (.ptr .outer))) with
  | true =>
    have got:=name_out w c z (by rwa [ptr]) (by rwa [ptr])
    simpa only [ptr,c,out,Bool.toNat_true,Nat.zero_lt_one,if_true] using got
  | false =>
    simpa only [ptr,c,out,Bool.toNat_false,lt_self_iff_false,Bool.false_eq_true,if_false] using control_out w c z

private theorem event_safe : Reg.ptr .outer∉emitEvent.changed := by decide

def writer := forInput (.ptr .outer) emitEvent event_safe

theorem writer_output (w : Word) : (writer.run w (zero Reg)).out=compact w := by
  let keys:=((events .top w).filterMap Event.key).dedup
  let bytes j:=(item .top w j).emit keys
  let I (j : ℕ) (s : Bank Reg) := s.reg (.ptr .outer)=j ∧ s.reg .zero=0 ∧ s.out=iterate j bytes
  have kee (s : Bank Reg) : (emitEvent.run w s).reg .zero=s.reg .zero :=
    emitEvent.keeps w s _ (by decide)
  have all:=forInput_invariant _ emitEvent event_safe w (zero Reg) I (by simp [I,iterate,zero]) (by
    intro j hj s curr
    obtain ⟨pos,z,out⟩:=curr
    have emitted:=emitEvent_out w s z (by rwa [pos])
    simp only [I,updated_reg,updated_out,if_true,reduceCtorEq,if_false,kee,z,emitted,
      emitEvent.keeps w s _ event_safe,pos,out,iterate_succ,bytes,keys]
    simp)
  have rows:=events_map .top w
  change (writer.run w (zero Reg)).out=(events .top w).flatMap (Event.emit keys)
  rw [rows,List.flatMap_map]
  exact all.2.2

theorem compact_writes : MachineReduction.Writes compact := by
  have native:=RingTape.writes writer
  simpa only [writer_output] using native

end PhysicalPnp.RingTapeSource.Machine

namespace PhysicalPnp.RingTapeSource

/-- A polynomial-clock ordinary one-head writer with output at the origin,
including the final delimiter and a fresh blank display outside the output. -/
theorem packedBytes_writes : MachineReduction.Writes packedBytes :=
  HistoryWriter.writes_comp normalize_writes Machine.compact_writes

theorem source_writes : MachineReduction.Writes (fun w=>render (WiringSATTriples.source w).formula) := by
  rw [←funext packedBytes_eq]
  exact packedBytes_writes

end PhysicalPnp.RingTapeSource
