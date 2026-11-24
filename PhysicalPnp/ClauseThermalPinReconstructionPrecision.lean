import PhysicalPnp.ClauseThermalPinReconstructionArray

/-!
# Sharp deterministic precision for all-false pin tomography

A single three-negative-literal clause is violated with probability either
zero or one eighth under every setting used by the reconstruction. Reporting
one sixteenth everywhere is compatible with every such clause at the closed
error tolerance. Two distinct triple supports already give different energies.
-/

namespace PhysicalPnp.ClauseThermalPinReconstruction

open LocalReferenceSpin (Formula)
open ClauseThermalPinTomography (WidthAtMost observed rates)
open ClauseProductMean (clause mean bitMass)

private def negative (k : Fin 4) : Formula 4 := [[(0,false),(1,false),(k,false)]]

private theorem negative_read (k : Fin 4) (a : k≠0) (b : k≠1) (s : Support 4) :
    reading (negative k) s=if 0∈s ∨ 1∈s ∨ k∈s then 0 else 1/8 := by
  have distinct : (([(0,false),(1,false),(k,false)] : List (Fin 4×Bool)).map Prod.fst).Nodup := by
    simp [a.symm,b.symm]
  simp only [reading,observed,negative,mean,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [ClauseProductMean.clause_distinct _ _ distinct]
  by_cases h₀ : (0:Fin 4)∈s <;> by_cases h₁ : (1:Fin 4)∈s <;> by_cases hk : k∈s <;>
    norm_num [bitMass,rates,h₀,h₁,hk]

private theorem boundary (k : Fin 4) (a : k≠0) (b : k≠1) (s : Support 4) :
    |1/16-reading (negative k) s|≤1/16 := by
  rw [negative_read k a b]
  split <;> norm_num [abs_of_nonneg (by norm_num : (0:ℚ)≤1/16)]

/-- All observed entries, including the empty setting, can be identical
at error exactly 1/16 on two single-clause proper ternary formulas. -/
theorem ambiguous_at_sixteenth :
    ∃ F G : Formula 4, F.length=1 ∧ G.length=1 ∧
      ClauseLinearProbe.Proper F ∧ ClauseLinearProbe.Proper G ∧
      (∀ s : Support 4, |1/16-reading F s|≤1/16 ∧ |1/16-reading G s|≤1/16) ∧
      ∃ x, EqualityChainCut.violations F x=1 ∧ EqualityChainCut.violations G x=0 := by
  refine ⟨negative 2,negative 3,rfl,rfl,?_,?_,
    fun s => ⟨boundary 2 (by decide) (by decide) s,boundary 3 (by decide) (by decide) s⟩,
    fun i => decide (i≠3),by decide⟩
  all_goals
    intro c hc
    obtain rfl := List.mem_singleton.mp hc
    decide

/-- Even arbitrary processing of the response function cannot recover all
energies at the closed tolerance. The positive algorithm uses strict error. -/
theorem no_decoder_at_sixteenth :
    ¬ ∃ decode : (Support 4→ℚ) → (Fin 4→Bool) → ℕ,
      ∀ (F : Formula 4), F.length=1 → ClauseLinearProbe.Proper F →
      ∀ read : Support 4→ℚ, (∀ s, s.card≤3 → |read s-reading F s|≤1/16) →
      ∀ x, decode read x=EqualityChainCut.violations F x := by
  rintro ⟨decode,correct⟩
  obtain ⟨F,G,one,two,pf,pg,close,x,v,w⟩ := ambiguous_at_sixteenth
  let read (_ : Support 4) : ℚ := 1/16
  have f := correct F one pf read (fun s _ => (close s).1) x
  have g := correct G two pg read (fun s _ => (close s).2) x
  omega

end PhysicalPnp.ClauseThermalPinReconstruction
