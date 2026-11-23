import PhysicalPnp.ClauseSpectralCompleteness

/-! Identify the complete executable moment search on each verifier formula
with the language of an energy-lowering flip on its physical lattice. -/

namespace PhysicalPnp.ClauseSpectralVerifier

open LocalReferenceSpin (Formula)

def language (V : Machine) (w t : Polynomial ℕ) : Language := fun x =>
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  (ClauseSpectralSearch.witness F (F.length-1)).isSome

theorem decision (F : Formula n) :
    (ClauseSpectralSearch.witness F (F.length-1)).isSome =
      decide (∃ mask, IsingImprovement.weight F mask < 0) := by
  apply Bool.eq_iff_iff.mpr
  rw [Option.isSome_iff_exists,decide_eq_true_eq,IsingImprovement.cuts_iff]
  exact (ClauseSpectralCompleteness.full F).trans nonempty_subtype.symm

theorem same_language (V : Machine) (w t : Polynomial ℕ) :
    language V w t = IsingImprovement.language V w t := by
  funext x
  exact decision (ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length))

theorem p_equals_np_iff : PEqualsNP ↔ ∀ (V : Machine) (w t : Polynomial ℕ),
    (∀ x,Thermal.TotalAt V x (w.eval x.length) (t.eval x.length)) → InP (language V w t) := by
  simp only [same_language,IsingImprovement.p_equals_np_iff_improvement]

end PhysicalPnp.ClauseSpectralVerifier
