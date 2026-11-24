import PhysicalPnp.OracleOrdinaryVerifierPrepare
import PhysicalPnp.OraclePhysicalPrefix
import PhysicalPnp.PaddedOracleOrdinary

/-! If the oracle itself has an ordinary polynomial-time implementation,
the associated unary language has an ordinary polynomial-time verifier.
The actual single head checks both fields of the original paired layout.
A relative separation for this language then gives a conditional
implication about ordinary P and NP. -/
namespace PhysicalPnp.OracleOrdinaryVerifier
open ConeLoader OraclePhysical

noncomputable def verifier (D : Machine) :=
  (table D).machine (Fintype.equivFin _) (Fintype.equivFin _)

noncomputable def arrangement : Polynomial ℕ :=
  (Polynomial.X+1)*(2*Polynomial.X+5)+3*Polynomial.X+5

theorem arrangement_eval (n : ℕ) : arrangement.eval n=preparationBudget n n := by
  simp [arrangement,preparationBudget]

/-- Every pair halts by the same polynomial in input length. If the
certificate is eligible, the actual ordinary decider runs on that
word from its own fresh initial configuration. -/
theorem verifies (D : Machine) (p : Polynomial ℕ) (a : Oracle)
    (decision : ∀w,(D.run (D.initial w []) (p.eval w.length)).control=.halt (a w)) (x w : Word) :
    ((verifier D).run ((verifier D).initial x w) ((arrangement+p).eval x.length)).control =
      .halt (if Good x w then a w else false) := by
  obtain ⟨u,cheap,ready⟩:=prepare D x.length x w [] (by simp)
  rw [←initial_stage] at ready
  have haltBy (t : ℕ) (b : Bool) (within : t≤(arrangement+p).eval x.length)
      (stop : ((table D).run ((table D).initialPair x w) t).ctrl=.inr b) :
      ((verifier D).run ((verifier D).initial x w) ((arrangement+p).eval x.length)).control=.halt b :=
    (verifier D).halt_persists _ within ((table D).machine_halts_pair _ _ x w t b stop)
  by_cases good : Good x w
  · rw [if_pos good]
    simp only [Prepared,if_pos good,List.reverse_nil,List.nil_append] at ready
    have simulated:=(linked_run D ready (p.eval x.length)).code
    have result:=decision w
    rw [good.2] at result
    rw [result] at simulated
    apply haltBy (u+p.eval x.length)
    · rw [Polynomial.eval_add,arrangement_eval]
      omega
    · rw [Table.run_add]
      exact simulated
  · rw [if_neg good]
    apply haltBy u
    · rw [Polynomial.eval_add,arrangement_eval]
      omega
    · simpa only [Prepared,if_neg good] using ready

private theorem abstract_check (a : Oracle) (x w : Word) :
    (verify x w).run a=(if Good x w then a w else false) := by
  unfold verify Good
  split <;> rfl

/-- Ordinary polynomial-time membership of the memory suffices for
ordinary NP membership of its existential unary slice language. -/
theorem transfer {a : Oracle} (implementation : PhysicalPnp.InP a) :
    PhysicalPnp.InNP (language a) := by
  obtain ⟨D,p,decision⟩:=implementation
  refine ⟨verifier D,Polynomial.X,arrangement+p,fun x w _=>⟨_,verifies D p a decision x w⟩,?_⟩
  intro x
  rw [verified]
  constructor
  · rintro ⟨w,len,hit⟩
    refine ⟨w,by simp [len],?_⟩
    rw [verifies D p a decision,←abstract_check,hit]
  · rintro ⟨w,_,hit⟩
    rw [verifies D p a decision,←abstract_check] at hit
    have read:=Control.halt.inj hit
    have len : w.length=x.length := by
      by_contra bad
      simp [verify,bad,UniqueProbeTranscript.Tree.run] at read
    exact ⟨w,len,read⟩

theorem excludes_equality {a : Oracle} (negative : ¬Native.InP a (language a)) :
    PhysicalPnp.InP a → ¬PEqualsNP :=
  fun implementation equality=>negative (PaddedOracle.ordinary_p a ((equality _).mpr (transfer implementation)))

theorem negative_target (B : ℕ) (base : Oracle) :
    ∃a : Oracle,(∀w : Word,w.length≤B → a w=base w) ∧ SparseAbove B a ∧
      Native.InNP a (language a) ∧ ¬Native.InP a (language a) ∧ (PhysicalPnp.InP a → ¬PEqualsNP) := by
  obtain ⟨a,fixed,sparse,verified,separated⟩:=Native.separation_any_prefix B base
  exact ⟨a,fixed,sparse,verified,separated,excludes_equality separated⟩

end PhysicalPnp.OracleOrdinaryVerifier
