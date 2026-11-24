import PhysicalPnp.FixedSearchNameCost
import PhysicalPnp.FixedSearchCrossingBound

/-! On the same canonical two-clause files, the search after renaming has
constant counted cost while any one-head machine realizing even the fixed
stage's verdict has a quadratic worst case. -/
namespace PhysicalPnp.FixedSearch.NameCost

open Crossing.Files (Payload file)

theorem raw_clock : ∃ u K : ℕ,
    (∀ (n : ℕ) (a b : Payload n), (search u (file a b)).isSome = decide (a≠b) ∧
      (Work.measured u (file a b)).2 ≤ K) ∧
    ∀ M : Machine, (∀ x : Word, ∃ t, (M.run (M.initial x []) t).control = .halt (search u x).isSome) →
      ∀ n : ℕ, 0<n → ∃ a : Payload n, ∀ t, (M.run (M.initial (file a a) []) t).control = .halt false →
        n*((n-1)/Crossing.bits M) ≤ 2*t := by
  obtain ⟨u,K,uniform⟩ := constant_cost
  have all (n : ℕ) (a b : Payload n) : (search u (file a b)).isSome = decide (a≠b) ∧
      (Work.measured u (file a b)).2 ≤ K := by
    have z := uniform (Crossing.Files.name a) (Crossing.Files.name b)
    refine ⟨Bool.eq_iff_iff.mpr ?_,z.2⟩
    rw [decide_eq_true_eq]
    exact z.1.trans (not_congr (Crossing.Files.value_injective n).eq_iff)
  refine ⟨u,K,all,fun M reader n positive => Crossing.quadratic M n positive (fun a b => ?_)⟩
  simpa only [(all n a b).1] using reader (file a b)

end PhysicalPnp.FixedSearch.NameCost
