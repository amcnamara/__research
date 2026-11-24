import PhysicalPnp.OracleCertificateEnumerationProgram
import PhysicalPnp.OracleCertificateEnumerationDigits

/-! Runtime certificates for loading and advancing the binary index on
the actual finite-control stack program. The unary input is retained for
each subsequent simulated checker call. -/
namespace PhysicalPnp.OracleCertificateEnumeration

open Parallel
open OraclePhysical (unary)

private abbrev back (add : Bool) : Mode q a := if add then .addBack else .subBack
private abbrev target (add : Bool) : Mode q a := if add then .load else .prep

macro "stack_tick" : tactic =>
  `(tactic | (apply Runs.one; simp [next,graph,bank,edits,bit,List.replicate_succ]))

private theorem rebuild (D : Machine) (add : Bool) (raw : Word) (n : ℕ) (s tmp : Word) :
    Runs D (.inl (back add)) (bank raw n s tmp [] []) (tmp.length+1)
      (.inl (target add)) (bank raw n (tmp.reverse++s) [] [] []) := by
  induction tmp generalizing s with
  | nil => cases add <;> simp only [List.reverse_nil,List.nil_append,List.length_nil,back,target] <;> stack_tick
  | cons b tmp ih =>
    have step : Runs D (.inl (back add)) (bank raw n s (b::tmp) [] []) 1
        (.inl (back add)) (bank raw n (b::s) tmp [] []) := by
      cases add <;> simp only [back] <;> stack_tick
    simpa [List.append_assoc,Nat.add_comm,Nat.add_left_comm] using step.join (ih (b::s))

theorem carry (D : Machine) (raw : Word) (n : ℕ) (s tmp : Word) :
    Runs D (.inl .carry) (bank raw n s tmp [] []) (2*s.length+tmp.length+2)
      (.inl .load) (bank raw n (tmp.reverse++increment s) [] [] []) := by
  induction s generalizing tmp with
  | nil =>
    have step : Runs D (.inl .carry) (bank raw n [] tmp [] []) 1
        (.inl .addBack) (bank raw n [true] tmp [] []) := by stack_tick
    exact (step.join (rebuild D true raw n [true] tmp)).mono (by simp; omega)
  | cons b s ih =>
    cases b with
    | false =>
      have step : Runs D (.inl .carry) (bank raw n (false::s) tmp [] []) 1
          (.inl .addBack) (bank raw n (true::s) tmp [] []) := by stack_tick
      exact (step.join (rebuild D true raw n (true::s) tmp)).mono (by simp; omega)
    | true =>
      have step : Runs D (.inl .carry) (bank raw n (true::s) tmp [] []) 1
          (.inl .carry) (bank raw n s (false::tmp) [] []) := by stack_tick
      have run := step.join (ih (false::tmp))
      simpa [increment,List.append_assoc] using run.mono (u:=2*(true::s).length+tmp.length+2) (by simp; omega)

theorem borrow (D : Machine) (raw : Word) (n : ℕ) (s tmp : Word) :
    match decrement s with
    | none => Runs D (.inl .minus) (bank raw n s tmp [] []) (2*s.length+tmp.length+2)
        (.inr false) (bank raw n [] (List.replicate s.length true++tmp) [] [])
    | some t => Runs D (.inl .minus) (bank raw n s tmp [] []) (2*s.length+tmp.length+2)
        (.inl .prep) (bank raw n (tmp.reverse++t) [] [] []) := by
  induction s generalizing tmp with
  | nil =>
    have step : Runs D (.inl .minus) (bank raw n [] tmp [] []) 1
        (.inr false) (bank raw n [] tmp [] []) := by stack_tick
    exact step.mono (by simp)
  | cons b s ih =>
    cases b with
    | true =>
      have step : Runs D (.inl .minus) (bank raw n (true::s) tmp [] []) 1
          (.inl .subBack) (bank raw n (false::s) tmp [] []) := by stack_tick
      exact (step.join (rebuild D false raw n (false::s) tmp)).mono (by simp; omega)
    | false =>
      have step : Runs D (.inl .minus) (bank raw n (false::s) tmp [] []) 1
          (.inl .minus) (bank raw n s (true::tmp) [] []) := by stack_tick
      have sub := ih (true::tmp)
      cases old : decrement s <;> simp only [old] at sub <;>
        simpa [decrement,old,List.append_assoc,List.replicate_succ'] using
          (step.join sub).mono (u:=2*(false::s).length+tmp.length+2) (by simp; omega)

private theorem loading (D : Machine) (done left : ℕ) :
    Runs D (.inl .load) (bank (unary left) (done+1) (digits done) [] [] [])
      (left*(2*(done+left)+3)+1)
      (.inl .prep) (bank [] (done+left+1) (digits (done+left)) [] [] []) := by
  induction left generalizing done with
  | zero => simp only [Nat.add_zero,Nat.zero_mul,Nat.zero_add,unary,List.replicate_zero]; stack_tick
  | succ s ih =>
    have step : Runs D (.inl .load) (bank (unary (s+1)) (done+1) (digits done) [] [] []) 1
        (.inl .carry) (bank (unary s) (done+1+1) (digits done) [] [] []) := by
      simp only [unary,List.replicate_succ]
      stack_tick
    have inc := carry D (unary s) (done+1+1) (digits done) []
    have result := (step.join inc).join (ih (done+1))
    rw [show done+(s+1)=done+1+s by omega]
    apply result.mono
    have small := width_le done
    simp only [List.length_nil,Nat.add_zero]
    rw [Nat.add_mul,one_mul]
    omega

theorem enter (D : Machine) (m : ℕ) :
    Runs D (.inl .first) (Stack.load Reg.raw bit (unary (m+1))) (m*(2*m+3)+2)
      (.inl .prep) (bank [] (m+1) (digits m) [] [] []) := by
  have initial : Stack.load Reg.raw (bit (a:=D.workSymbols)) (unary (m+1)) = bank (unary (m+1)) 0 [] [] [] [] := by
    funext r; cases r <;> simp [Stack.load,unary,bank,row]
  rw [initial]
  have step : Runs D (.inl .first) (bank (unary (m+1)) 0 [] [] [] []) 1 (.inl .load)
      (bank (unary m) 1 [] [] [] []) := by
    simp only [unary,List.replicate_succ]
    stack_tick
  have result := step.join (loading D 0 m)
  simpa using result.mono (u:=m*(2*m+3)+2) (by simp; omega)

end PhysicalPnp.OracleCertificateEnumeration
