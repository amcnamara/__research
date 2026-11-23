import PhysicalPnp.BinarySATVerifier
import PhysicalPnp.BinarySATGrammar

/-! Membership of the repository's binary SAT target on arbitrary words.
The certificate is a sign-selection mask, and the clock counts transitions
of the original single-head numerical machine. -/
namespace PhysicalPnp.BinarySATMembership

open BinarySATVerifier BinarySATGrammar

noncomputable def verifier : Machine := BinarySATWindows.machine BinarySATProgram.program

noncomputable def instructionBound : Polynomial ℕ :=
  let n := Polynomial.X
  n*(n*(2*n+3)+2)+2*n+3

noncomputable def clock : Polynomial ℕ := 4*instructionBound*(2*Polynomial.X+2)

theorem instructionBound_eval (n : ℕ) : instructionBound.eval n = ticks n := by
  simp [instructionBound,ticks,outerTicks,pairTicks]

theorem clock_eval (n : ℕ) : clock.eval n = 4*ticks n*(2*n+2) := by
  simp [clock,instructionBound_eval]

theorem accepts_iff (x w : Word) : accepts x w = true ↔
    w.length=x.length ∧ valid x w=true ∧ Consistent (selected x w) := by
  simp [accepts,pass,valid,scan,agree_iff,and_assoc]

/-- Every admissible certificate halts at the explicit polynomial clock.
A shorter mask rejects even when its underlying zip would be well formed. -/
theorem verifies (x w : Word) (short : w.length≤x.length) :
    (verifier.run (verifier.initial x w) (clock.eval x.length)).control = .halt (accepts x w) := by
  obtain ⟨t,ht,ok⟩ := abstract_run x w
  have exactTime := BinarySATWindows.runs BinarySATProgram.program x w ok
  apply verifier.halt_persists _ _ exactTime
  rw [clock_eval]
  convert Nat.mul_le_mul (Nat.mul_le_mul_left 4 ht) (show x.length+w.length+2 ≤ 2*x.length+2 by omega) using 1
  ring

theorem inNP : InNP HistoryCNF.binarySATLanguage := by
  refine ⟨verifier,Polynomial.X,clock,?_,?_⟩
  · intro x w short
    exact ⟨accepts x w,verifies x w (by simpa using short)⟩
  · intro x
    rw [sat_iff]
    constructor
    · rintro ⟨w,len,valid,consistent⟩
      have ok := (accepts_iff x w).2 ⟨len,valid,consistent⟩
      exact ⟨w,by simp [len],ok ▸ verifies x w len.le⟩
    · rintro ⟨w,hs,yes⟩
      have real := verifies x w (by simpa using hs)
      exact ⟨w,(accepts_iff x w).1 (Control.halt.inj (real.symm.trans yes))⟩

end PhysicalPnp.BinarySATMembership
