import PhysicalPnp.ReversibleLineSchedule

/-!
# A length-programmed tally outside the repository's native NP

Enumerate finite verifier tables together with both polynomial bounds.
The advice bit at index n is the complement of the nth verifier's answer on
the length-n unary word. Polynomially bounded schedules can realize that
tally by the two-gate ordering construction even though every uniform
compiled reader fails on an ordinary word.
-/

namespace PhysicalPnp.ReversibleLine.Schedule

open private Candidate candidateLanguage countable_machines from PhysicalPnp.FiniteObservation

theorem outside_native_np : ∃ bit : ℕ→Bool, ¬InNP (BackgroundAdvice.tally bit) := by
  classical
  letI := countable_machines
  letI : Countable (Polynomial ℕ) := by
    letI : Countable (AddMonoidAlgebra ℕ ℕ) := (inferInstance : Countable (ℕ →₀ ℕ))
    exact (Polynomial.toFinsupp_injective (R:=ℕ)).countable
  letI : Nonempty Machine := ⟨{
    extraStates := 0
    workSymbols := 0
    transition _ s := ⟨.stay,.halt false,s⟩ }⟩
  obtain ⟨code,onto⟩ := exists_surjective_nat Candidate
  let bit (n : ℕ) := !(candidateLanguage (code n) (List.replicate n false))
  refine ⟨bit,?_⟩
  rintro ⟨M,w,t,_,spec⟩
  obtain ⟨n,hn⟩ := onto (M,w,t)
  let x := List.replicate n false
  have positive : BackgroundAdvice.tally bit x=candidateLanguage (M,w,t) x := by
    apply Bool.eq_iff_iff.mpr
    simpa only [candidateLanguage,decide_eq_true_eq] using spec x
  have opposite : BackgroundAdvice.tally bit x=!(candidateLanguage (M,w,t) x) := by
    simp [BackgroundAdvice.tally,x,bit,hn]
  rw [positive] at opposite
  exact (Bool.eq_not_self _).mp opposite

theorem strict_gap : ∃ bit : ℕ→Bool, let L := BackgroundAdvice.tally bit
    Quantum.InQuantumLineP L ∧ ¬InNP L ∧ ¬Uniform.Recognizes L := by
  obtain ⟨bit,hard⟩ := outside_native_np
  exact ⟨bit,Quantum.reversible_subset (tally_reversible bit),hard,
    fun h => hard (p_subset_np ((Uniform.inP_iff _).mpr h))⟩

end PhysicalPnp.ReversibleLine.Schedule
