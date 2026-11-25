import PhysicalPnp.RingTapeCursors
import PhysicalPnp.RingTapeSourceRanks

/-! A fixed native cursor loop appends a bounded unary field. The source
register is preserved, the scratch register ends at the input delimiter,
and the clock is valid from every initial bank. -/
namespace PhysicalPnp.RingTape
open HistoryWriter.Stream
variable {R : Type} [DecidableEq R]

def textProgram : Word → Program R
  | [] => skip
  | b::bs => seq (emit b) (textProgram bs)

@[simp] theorem textProgram_changed (bs : Word) : (textProgram (R:=R) bs).changed=[] := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact ih

theorem textProgram_run (bs : Word) (w : Word) (a : Bank R) :
    (textProgram bs).run w a=⟨a.reg,a.out++bs⟩ := by
  induction bs generalizing a with
  | nil => simp [textProgram,skip]
  | cons b bs ih => simp [textProgram,seq,emit,ih,push]

private def burstBody (src scratch : R) (m : ℕ) : Program R :=
  branch scratch (fun v => v.right (some src)) (textProgram (List.replicate m true)) skip

private theorem burstSafe (src scratch : R) (m : ℕ) : scratch∉(burstBody src scratch m).changed := by
  simp [burstBody,branch,skip]

def burst (src scratch : R) (_ : src≠scratch) (m : ℕ) : Program R :=
  forInput scratch (burstBody src scratch m) (burstSafe src scratch m)

@[simp] theorem burst_changed (src scratch : R) (sep : src≠scratch) (m : ℕ) :
    (burst src scratch sep m).changed=[scratch] := by simp [burst,forInput,burstBody,branch,skip]

theorem burst_run (src scratch : R) (sep : src≠scratch) (m : ℕ) (w : Word) (b : Bank R) :
    (burst src scratch sep m).run w b=
      ⟨Function.update b.reg scratch w.length,b.out++List.replicate (m*min w.length (b.reg src)) true⟩ := by
  let I (j : ℕ) (s : Bank R) := s.reg=Function.update b.reg scratch j ∧
    s.out=b.out++List.replicate (m*min j (b.reg src)) true
  have sweep : I w.length ((burst src scratch sep m).run w b) := by
    apply forInput_invariant scratch (burstBody src scratch m) (burstSafe src scratch m) w b I
    · simp [I,HistoryWriter.Stream.set]
    · intro j _ s h
      obtain ⟨regs,out⟩ := h
      have here : s.reg scratch=j := by simp [regs]
      have source : s.reg src=b.reg src := by simp [regs,Function.update_of_ne sep]
      have test : (view w s scratch).right (some src)=decide (j<b.reg src) := by
        simp [view,at_,here,source]
      by_cases ahead : j<b.reg src
      · simp only [I,burstBody,branch,test,decide_eq_true ahead,if_true,textProgram_run,
          HistoryWriter.Stream.set,here,regs,Function.update_idem,out,
          Nat.min_eq_left (Nat.le_of_lt ahead),Nat.min_eq_left (Nat.succ_le_of_lt ahead),
          Nat.mul_succ,List.replicate_add,List.append_assoc,Function.update_self,true_and,and_self]
      · have done_ := Nat.le_of_not_gt ahead
        simp [I,burstBody,branch,test,ahead,skip,HistoryWriter.Stream.set,here,regs,
          Function.update_idem,out,Nat.min_eq_right done_,Nat.min_eq_right (Nat.le_succ_of_le done_)]
  apply bank_eq
  · intro i; exact congrFun sweep.1 i
  · exact sweep.2

def unaryField (src scratch : R) (sep : src≠scratch) (m tag : ℕ) : Program R :=
  seq (burst src scratch sep m) (textProgram (RingTapeSource.unary tag))

@[simp] theorem unaryField_changed (src scratch : R) (sep : src≠scratch) (m tag : ℕ) :
    (unaryField src scratch sep m tag).changed=[scratch] := by simp [unaryField,seq]

theorem unaryField_run (src scratch : R) (sep : src≠scratch) (m tag : ℕ) (w : Word) (b : Bank R) :
    (unaryField src scratch sep m tag).run w b=
      ⟨Function.update b.reg scratch w.length,b.out++RingTapeSource.unary (m*min w.length (b.reg src)+tag)⟩ := by
  change (textProgram _).run w ((burst src scratch sep m).run w b)=_
  rw [burst_run,textProgram_run]
  simp only [RingTapeSource.unary,List.replicate_add,List.append_assoc]

end PhysicalPnp.RingTape
