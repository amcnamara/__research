import Mathlib.Tactic

namespace ExternalParityCharge

/- For a measured dependency, the total change of the crossing products
   is independent of the opposite component. The incoming changes at
   the two reference words coincide link by link after summing. -/
theorem clean {K X Y : Type*} [Field K]
    (p q : X → Y → K) (low high : X) (oriented proposed : Y)
    (cross : ∀ y, p low y + q low y - (p high y + q high y) =
      p low oriented + q low oriented - (p high oriented + q high oriented))
    (incoming : q low proposed - q high proposed = q low oriented - q high oriented)
    (outgoing : p low oriented = p high oriented) :
    p low proposed - p high proposed = 0 := by
  linear_combination cross proposed - incoming + outgoing

/- V is the space of row masks on unpinned selectors in one component.
   T contains the measured projections and S the originals kept by
   elimination. The source of a retained row determines its candidate flag.
   For a defect at a pinned opposite selector, restrict Y to preserve its pin. -/
theorem locate {K V X Y : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : Submodule K V) (T : Set V) (span : A ≤ Submodule.span K T)
    (row : V →ₗ[K] K) (candidate : V → Prop)
    (S : Set V) (basis_span : Submodule.span K T ≤ Submodule.span K S)
    (test : ∀ f ∈ S, ¬candidate f → row f = 0)
    (g : V) (hg : g ∈ A) (p q : X → Y → K) (low high : X) (actual proposed : Y)
    (identity : row g = p low proposed - p high proposed)
    (cross : ∀ y, p low y + q low y - (p high y + q high y) =
      p low actual + q low actual - (p high actual + q high actual))
    (incoming : q low proposed = q high proposed)
    (edit : p low actual + q low actual ≠ p high actual + q high actual) :
    ∃ f ∈ S, candidate f ∧ row f ≠ 0 := by
  have nz : row g ≠ 0 := by
    rw [identity]
    intro bad
    have h := cross proposed
    rw [sub_eq_zero.mp bad, incoming, sub_self] at h
    exact edit (sub_eq_zero.mp h.symm)
  by_contra missing
  have sub : Submodule.span K S ≤ LinearMap.ker row := by
    apply Submodule.span_le.mpr
    intro v hv
    apply LinearMap.mem_ker.mpr
    by_cases priced : candidate v
    · by_contra ne
      exact missing ⟨v, hv, priced, ne⟩
    exact test v hv priced
  exact nz (LinearMap.mem_ker.mp (sub (basis_span (span hg))))

#print axioms clean
#print axioms locate

end ExternalParityCharge
