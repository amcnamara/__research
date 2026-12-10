import Std

namespace ExceptionalPrismWeights

/-- Relative one-sided error survives the sum over every compatible sector.
    All exact and approximate weights have first been put on a common integer scale. -/
theorem sum_sector_bound (a b : Nat) (sectors : List (Nat × Nat))
    (bounded : ∀ p ∈ sectors, b * p.1 ≤ a * p.2) :
    b * (sectors.map Prod.fst).sum ≤ a * (sectors.map Prod.snd).sum := by
  induction sectors with
  | nil => simp
  | cons p ps ih =>
    have head := bounded p (by simp)
    have tail := ih (fun q hq => bounded q (by simp [hq]))
    simpa [Nat.mul_add] using Nat.add_le_add head tail

/-- One more relative factor pays for normalization; the number of sectors
    does not enter this bound on a normalized atom. Swapping exact and
    approximate weights gives its lower counterpart. -/
theorem normalized_sector_bound (a b approx exact trueTotal approxTotal : Nat)
    (atomBound : b * approx ≤ a * exact) (sumBound : b * trueTotal ≤ a * approxTotal) :
    (b * b) * (approx * trueTotal) ≤ (a * a) * (exact * approxTotal) := by
  calc
    (b * b) * (approx * trueTotal) = (b * approx) * (b * trueTotal) := by ac_rfl
    _ ≤ (a * exact) * (a * approxTotal) := Nat.mul_le_mul atomBound sumBound
    _ = (a * a) * (exact * approxTotal) := by ac_rfl

/-- Both exact two-clique laws have disjoint quarter-TV neighborhoods even
    after each pays a cold marginal error of 1/1000. -/
theorem two_clique_separation :
    2 * 1000 * (64 * 50) > (1000 + 4) * (113 * 50) + 2 * 1000 * 113 := by decide

#print axioms sum_sector_bound
#print axioms normalized_sector_bound
#print axioms two_clique_separation
end ExceptionalPrismWeights
