import PhysicalPnp.SharingCircleTapeLength
import PhysicalPnp.WiringContextualRing
import PhysicalPnp.MachineReduction
import PhysicalPnp.TapeSweep

/-! Bit length and single-head travel time for the contextual sharing-circle file. -/

namespace PhysicalPnp.SharingCircle.TapeLength

open WiringContextual
open private delimiter outside from PhysicalPnp.MachineReduction

private theorem context_size (e p : Order n) (dim : n=311430) :
    (word e p).length=357550225 := by
  subst n
  have length := length_by_layers e p (by decide) 19 (by decide)
  have widths : (∑ j ∈ Finset.range 19, (311430-2^j)) = 5392883 := by decide +kernel
  rw [widths] at length
  omega

/-- Exact number of bits of the compiled file from the 3,535-bit contextual instance. -/
theorem context_length : (SingleRailSAT.file Raw.word).length=357550225 := by
  rw [SingleRailSAT.file_eq]
  exact context_size _ _ Ring.dimensions

private theorem visit_of_change (M : Machine) (c : M.Config) (j : ℤ) (t : ℕ)
    (changed : (M.run c t).tape j≠c.tape j) : ∃ k<t, (M.run c k).pos=j := by
  induction t with
  | zero => exact (changed rfl).elim
  | succ t ih =>
    by_cases here : (M.run c t).pos=j
    · exact ⟨t,Nat.lt_succ_self _,here⟩
    · have same : (M.run c (t+1)).tape j=(M.run c t).tape j := by
        simp [Machine.run,Machine.step,Function.update_of_ne (Ne.symm here)]
      obtain ⟨k,hk,visit⟩ := ih (fun h => changed (same.trans h))
      exact ⟨k,by omega,visit⟩

/-- Writing a new delimiter beyond the original file and returning the head to
the origin requires at least twice the output length in native transitions. -/
theorem fresh_round_trip (M : Machine) (out : Symbol M.workSymbols → Mark)
    (blank : out (.inl .blank)=.blank) (x y : Word) (t : ℕ) (grows : x.length<y.length)
    (fresh : MachineReduction.Fresh M out y (M.run (M.initial x []) t)) :
    2*y.length≤t := by
  have changed : (M.run (M.initial x []) t).tape y.length≠(M.initial x []).tape y.length := by
    intro equal
    have endMark := congrFun fresh.2 (y.length:ℤ)
    change out ((M.run (M.initial x []) t).tape y.length)=layout y [] y.length at endMark
    rw [equal,delimiter] at endMark
    change out (.inl (layout x [] y.length))=.delimiter at endMark
    rw [outside x grows,blank] at endMark
    contradiction
  obtain ⟨k,hk,visit⟩ := visit_of_change M (M.initial x []) y.length t changed
  have outward := (M.head_range (M.initial x []) k).2
  change (M.run (M.initial x []) k).pos≤0+(k:ℤ) at outward
  have inward := (M.head_range (M.run (M.initial x []) k) (t-k)).1
  rw [←TapeSweep.run_add, show k+(t-k)=t by omega, fresh.1, visit] at inward
  rw [visit] at outward
  omega

/-- This bound applies to any blank-preserving decoded fresh output on the original
single tape, with any finite alphabet and any running time. -/
theorem context_round_trip (M : Machine) (out : Symbol M.workSymbols → Mark)
    (blank : out (.inl .blank)=.blank) (t : ℕ)
    (fresh : MachineReduction.Fresh M out (SingleRailSAT.file Raw.word)
      (M.run (M.initial Raw.word []) t)) : 715100450≤t := by
  have bound := fresh_round_trip M out blank Raw.word (SingleRailSAT.file Raw.word) t
    (by rw [Raw.input_length,context_length]; decide) fresh
  simpa only [context_length] using bound

/-- Every polynomial deadline certifying this word writer has the same lower bound
at input length 3,535. The correctness premise is the one in `MachineReduction.Writes`. -/
theorem context_clock (M : Machine) (out : Symbol M.workSymbols → Mark)
    (clock : Polynomial ℕ) (blank : out (.inl .blank)=.blank)
    (writes : ∀ x : Word, ∃ t≤clock.eval x.length, ∃ b,
      (M.run (M.initial x []) t).control=.halt b ∧
        MachineReduction.Fresh M out (SingleRailSAT.file x) (M.run (M.initial x []) t)) :
    715100450≤clock.eval 3535 := by
  obtain ⟨t,deadline,_,_,fresh⟩ := writes Raw.word
  rw [Raw.input_length] at deadline
  exact (context_round_trip M out blank t fresh).trans deadline

end PhysicalPnp.SharingCircle.TapeLength
