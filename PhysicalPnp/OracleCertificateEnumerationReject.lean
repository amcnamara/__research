import PhysicalPnp.OracleCertificateEnumerationCounter

/-! The same finite program rejects an input containing a one, regardless
of its position in the input. This supplies a decider on all binary words. -/
namespace PhysicalPnp.OracleCertificateEnumeration

open Parallel OraclePhysical

private theorem split_input (x : Word) : x=unary x.length ∨ ∃ j rest,x=unary j++true::rest := by
  induction x with
  | nil => left; rfl
  | cons b x ih =>
    cases b with
    | true => exact Or.inr ⟨0,x,rfl⟩
    | false =>
      rcases ih with h | ⟨j,w,eq⟩
      · left; change false::x=false::unary x.length; rw [←h]
      · right; exact ⟨j+1,w,congrArg (false::·) eq⟩

private theorem load_bad (D : Machine) (done k : ℕ) (rest : Word) :
    Runs D (.inl .load) (bank (unary k++true::rest) (done+1) (digits done) [] [] [])
      (k*(2*(done+k)+3)+1) (.inr false)
      (bank (true::rest) (done+k+1) (digits (done+k)) [] [] []) := by
  induction k generalizing done with
  | zero => simp only [unary,List.replicate_zero,List.nil_append,Nat.zero_mul,Nat.zero_add,Nat.add_zero]; stack_tick
  | succ k ih =>
    have step : Runs D (.inl .load) (bank (unary (k+1)++true::rest) (done+1) (digits done) [] [] []) 1
        (.inl .carry) (bank (unary k++true::rest) (done+1+1) (digits done) [] [] []) := by
      simp only [unary,List.replicate_succ,List.cons_append]
      stack_tick
    have inc := carry D (unary k++true::rest) (done+1+1) (digits done) []
    have result := (step.join inc).join (ih (done+1))
    rw [show done+(k+1)=done+1+k by omega]
    apply result.mono
    have small := width_le done
    simp only [List.length_nil,Nat.add_zero]
    rw [Nat.add_mul,one_mul]
    omega

theorem reject (D : Machine) (x : Word) (bad : x ≠ unary x.length) :
    ∃ b,Runs D (.inl .first) (Stack.load Reg.raw bit x) (x.length*(2*x.length+3)+2) (.inr false) b := by
  have initial : Stack.load Reg.raw (bit (a:=D.workSymbols)) x=bank x.reverse 0 [] [] [] [] := by
    funext r; cases r <;> simp [Stack.load,bank,row]
  rw [initial]
  rcases split_input x.reverse with good|⟨j,w,h⟩
  · apply False.elim (bad ?_)
    simpa [unary] using congrArg List.reverse good
  · have size : j+1 ≤ x.length := by
      have hsize:=congrArg List.length h
      simp [unary] at hsize; omega
    rw [h]
    cases j with
    | zero =>
      have one : Runs D (.inl .first) (bank (true::w) 0 [] [] [] []) 1 (.inr false)
          (bank (true::w) 0 [] [] [] []) := by stack_tick
      exact ⟨_,one.mono (by omega)⟩
    | succ j =>
      have one : Runs D (.inl .first) (bank (unary (j+1)++true::w) 0 [] [] [] []) 1
          (.inl .load) (bank (unary j++true::w) 1 [] [] [] []) := by
        simp only [unary,List.replicate_succ,List.cons_append]; stack_tick
      refine ⟨_,(one.join (load_bad D 0 j w)).mono ?_⟩
      simp only [Nat.zero_add]
      have mul : j*(2*j+3) ≤ x.length*(2*x.length+3) := Nat.mul_le_mul (by omega) (by omega)
      omega

end PhysicalPnp.OracleCertificateEnumeration
