import PhysicalPnp.ClauseThermalHiddenFluctuation
import PhysicalPnp.UniformFiniteMoments

/-! Compute the unpinned mean and variance from the public host count.
The nine-site padding blocks occupy disjoint factors of the uniform cube. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple.Fluctuation

open scoped BigOperators
open EqualityChainCut (violations)
open private background signal split_energy from PhysicalPnp.ClauseThermalHiddenFluctuation
open private relabel_energy from PhysicalPnp.SpectralRawFormula

def meanEnergy (n : ℕ) : ℚ := 1 + 3*n/2
def noVariance (n : ℕ) : ℚ := 3*n/4

private def localDeviation (s : Fin 9 → Bool) : ℚ := (violations ClauseRegularPad.block s : ℚ) - 3/2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem block_moments :
    UniformFiniteMoments.moment localDeviation 1 = 0 ∧
    UniformFiniteMoments.moment localDeviation 2 = 3/4 ∧
    UniformFiniteMoments.moment localDeviation 4 = 105/64 := by
  simp only [UniformFiniteMoments.moment, Fintype.expect_eq_sum_div_card]
  decide +kernel

private def groups (n : ℕ) : Config n ≃ (Fin n → (Fin 9 → Bool)) :=
  (Equiv.arrowCongr (ClauseRegularPad.index n).symm (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

private theorem grouped (x : Config n) :
    background n x - meanEnergy n = UniformFiniteMoments.total localDeviation n (groups n x) := by
  have single (i : Fin n) : violations (ClauseRegularPad.mounted i) x =
      violations ClauseRegularPad.block (groups n x i) := relabel_energy _ _ x
  have add (ids : List (Fin n)) : violations (ids.flatMap ClauseRegularPad.mounted) x =
      (ids.map (fun i => violations ClauseRegularPad.block (groups n x i))).sum := by
    induction ids with
    | nil => rfl
    | cons i ids ih =>
      change violations (ClauseRegularPad.mounted i ++ ids.flatMap ClauseRegularPad.mounted) x = _
      have append : violations (ClauseRegularPad.mounted i ++ ids.flatMap ClauseRegularPad.mounted) x =
          violations (ClauseRegularPad.mounted i) x + violations (ids.flatMap ClauseRegularPad.mounted) x := by
        simp [violations]
      rw [append, single, ih]
      rfl
  simp only [background, meanEnergy, common, add, ← List.ofFn_eq_map, List.sum_ofFn, Nat.cast_sum,
    UniformFiniteMoments.total, localDeviation, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem baseline_as_moment (n k : ℕ) :
    baselineMoment n k = UniformFiniteMoments.moment (background n) k := by
  simp [UniformFiniteMoments.moment, baselineMoment, Fintype.expect_eq_sum_div_card, Config, Fintype.card_fun]

private theorem centered_background (n : ℕ) :
    UniformFiniteMoments.moment (fun x => background n x - meanEnergy n) 1 = 0 ∧
    UniformFiniteMoments.moment (fun x => background n x - meanEnergy n) 2 = noVariance n ∧
    UniformFiniteMoments.moment (fun x => background n x - meanEnergy n) 4 =
      (108*(n:ℚ)^2 - 3*n)/64 := by
  have atOrder (k : ℕ) : UniformFiniteMoments.moment (fun x => background n x - meanEnergy n) k =
      UniformFiniteMoments.moment (UniformFiniteMoments.total localDeviation n) k :=
    Fintype.expect_equiv (groups n) _ _ (fun x => congrArg (·^k) (grouped x))
  obtain ⟨one, two, four⟩ := UniformFiniteMoments.centered localDeviation block_moments.1 n
  rw [block_moments.2.1] at two four
  rw [block_moments.2.2] at four
  rw [atOrder, atOrder, atOrder, one, two, four]
  exact ⟨rfl, by unfold noVariance; ring, by ring⟩

theorem calibration (n : ℕ) :
    baselineMoment n 1 = meanEnergy n ∧ baselineMoment n 2 = (meanEnergy n)^2 + noVariance n := by
  obtain ⟨one, two, _⟩ := centered_background n
  obtain ⟨m, v⟩ := UniformFiniteMoments.translate (background n) (meanEnergy n)
  rw [one] at m
  rw [two] at v
  have eq : UniformFiniteMoments.moment (background n) 1 = meanEnergy n := by linarith
  rw [eq] at v
  rw [baseline_as_moment, baseline_as_moment]
  exact ⟨eq, by linarith⟩

theorem calibrated_variance (T : Triple n) (b : Bool) :
    moment T b 2 - (moment T b 1)^2 = noVariance n + if b then 1 else 0 := by
  rw [variance, (calibration n).1, (calibration n).2]
  ring

theorem calibrated_second (T : Triple n) (b : Bool) :
    moment T b 2 = (meanEnergy n)^2 + noVariance n + if b then 1 else 0 := by
  rw [second, (calibration n).2]

theorem hundred (T : Triple 100) :
    moment T false 1 = 151 ∧ moment T true 1 = 151 ∧ moment T false 2 = 22876 ∧
    moment T true 2 = 22877 := by
  norm_num [first, (calibration 100).1, calibrated_second, meanEnergy, noVariance]

end PhysicalPnp.ClauseThermalHiddenTriple.Fluctuation
