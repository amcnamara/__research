import PhysicalPnp.ClauseThermalHiddenCalibration

/-! An executable, unpinned reader needs only the violation counts of
independently uniform configurations. Centering at the known common mean
gives a quadratic sample budget in the number of hosts. -/
namespace PhysicalPnp.ClauseThermalHiddenTriple.Fluctuation

open scoped BigOperators
open EqualityChainCut (violations)
open private background signal split_energy from PhysicalPnp.ClauseThermalHiddenFluctuation
open private centered_background from PhysicalPnp.ClauseThermalHiddenCalibration

private def energy (T : Triple n) (b : Bool) (x : Config n) : ℚ := violations (form T b) x
private def score (T : Triple n) (b : Bool) (x : Config n) : ℚ := (energy T b x - meanEnergy n)^2
private def level (n : ℕ) (b : Bool) : ℚ := noVariance n + if b then 1 else 0

private theorem measured_power (T : Triple n) (b : Bool) (k : ℕ) :
    UniformFiniteMoments.moment (energy T b) k = moment T b k := by
  simp [UniformFiniteMoments.moment, moment, energy, ClauseMomentPrecision.mean, ClauseMomentPrecision.total,
    Fintype.expect_eq_sum_div_card, Config, Fintype.card_fun]

private theorem score_mean (T : Triple n) (b : Bool) : UniformFiniteMoments.moment (score T b) 1 = level n b := by
  have h := (UniformFiniteMoments.translate (energy T b) (meanEnergy n)).2
  rw [measured_power, measured_power, calibrated_second, first, (calibration n).1] at h
  change (𝔼 x, ((energy T b x - meanEnergy n)^2)^1) = _
  simp only [pow_one]
  change UniformFiniteMoments.moment (fun x => energy T b x - meanEnergy n) 2 = _
  rw [h]
  unfold level
  ring

private theorem fourth_of_sum (a b : ℚ) : (a+b)^4 ≤ 8*(a^4+b^4) := by
  have h := mul_nonneg (sq_nonneg (a-b))
    (show 0 ≤ 5*(a+b)^2 + 2*a^2 + 2*b^2 by positivity)
  nlinarith only [h]

private theorem score_square (T : Triple n) (b : Bool) :
    UniformFiniteMoments.moment (score T b) 2 ≤ 14*((n:ℚ)+1)^2 := by
  have individual (x : Config n) : (score T b x)^2 ≤ 8*((background n x - meanEnergy n)^4+1) := by
    let s : ℚ := if b then signal T x else 0
    have bound : s^4 ≤ 1 := by
      cases b
      · norm_num [s]
      · dsimp [s, signal]; split <;> norm_num
    have equal : energy T b x - meanEnergy n = (background n x - meanEnergy n) + s := by
      rw [energy, split_energy]; dsimp [s]; ring
    calc
      (score T b x)^2 = ((background n x - meanEnergy n)+s)^4 := by rw [score, equal]; ring
      _ ≤ _ := (fourth_of_sum _ _).trans (by linarith)
  have bound := Finset.expect_le_expect (s:=Finset.univ) (fun x _ => individual x)
  simp only [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const] at bound
  change UniformFiniteMoments.moment (score T b) 2 ≤
    8*(UniformFiniteMoments.moment (fun x => background n x - meanEnergy n) 4 + 1) at bound
  rw [(centered_background n).2.2] at bound
  nlinarith [show (0:ℚ) ≤ n by positivity, sq_nonneg (n:ℚ)]

/-- Decide from the physical counts alone. The sample mean of squared
deviations is compared to the midpoint between the two possible variances. -/
def sampledVerdict (n : ℕ) (counts : Fin t → ℕ) : Bool :=
  decide ((t:ℚ)*(noVariance n+1/2) ≤ ∑ j, ((counts j:ℚ)-meanEnergy n)^2)

def failure (T : Triple n) (b : Bool) (t : ℕ) : ℚ :=
  𝔼 xs : Fin t → Config n, if sampledVerdict n (fun i => violations (form T b) (xs i)) = b then 0 else 1

private theorem wrong {r c v : ℚ} (b : Bool) (mismatch : decide (r*(c+1/2) ≤ v) ≠ b) :
    r/2 ≤ |v-r*(c+if b then 1 else 0)| := by
  cases b
  · have above : r*(c+1/2) ≤ v := by simpa using mismatch
    simp only [Bool.false_eq_true, if_false, add_zero]
    exact (show r/2 ≤ v-r*c by linarith only [above]).trans (le_abs_self _)
  · have below : v < r*(c+1/2) := by simpa using mismatch
    simp only [if_true]
    exact (show r/2 ≤ -(v-r*(c+1)) by linarith only [below]).trans (neg_le_abs _)

theorem sample_budget (T : Triple n) (b : Bool) (t : ℕ) (enough : 168*(n+1)^2 ≤ t) :
    failure T b t ≤ 1/3 := by
  let f := fun x => score T b x - level n b
  obtain ⟨mean, variance⟩ := UniformFiniteMoments.translate (score T b) (level n b)
  rw [score_mean] at mean variance
  have zero : UniformFiniteMoments.moment f 1 = 0 := by simpa [f] using mean
  have size : UniformFiniteMoments.moment f 2 ≤ 14*((n:ℚ)+1)^2 := by
    change UniformFiniteMoments.moment (fun x => score T b x - level n b) 2 ≤ _
    rw [variance]
    nlinarith only [score_square T b, sq_nonneg (level n b)]
  have pos : 0 < t := lt_of_lt_of_le (by positivity) enough
  have positive : (0:ℚ) < t := by exact_mod_cast pos
  have budget : (168:ℚ)*((n:ℚ)+1)^2 ≤ t := by exact_mod_cast enough
  have event : failure T b t ≤ UniformFiniteMoments.errorMass f t ((t:ℚ)/2) := by
    apply Finset.expect_le_expect
    intro xs _
    by_cases equal : sampledVerdict n (fun i => violations (form T b) (xs i)) = b
    · simp only [equal, if_true]
      split <;> norm_num
    · have hit := wrong b equal
      have centered : UniformFiniteMoments.total f t xs =
          (∑ j, ((violations (form T b) (xs j):ℚ) - meanEnergy n)^2) - t*level n b := by
        simp [UniformFiniteMoments.total, f, score, energy, Finset.sum_sub_distrib]
      have large : (t:ℚ)/2 ≤ |UniformFiniteMoments.total f t xs| := by
        rw [centered]; exact hit
      simp [equal, large]
  have tail := UniformFiniteMoments.chebyshev f zero t ((t:ℚ)/2) (by positivity)
  have bound := (mul_le_mul_of_nonneg_left event (sq_nonneg _)).trans
    (tail.trans (mul_le_mul_of_nonneg_left size positive.le))
  have reserve := mul_nonneg positive.le (sub_nonneg.mpr budget)
  have cut : (t:ℚ)*(14*((n:ℚ)+1)^2) ≤ ((t:ℚ)/2)^2*(1/3) := by nlinarith only [reserve]
  exact le_of_mul_le_mul_left (bound.trans cut) (by positivity)

theorem hundred_shots (T : Triple 100) (b : Bool) : failure T b 1713768 ≤ 1/3 :=
  sample_budget T b _ (by decide)

end PhysicalPnp.ClauseThermalHiddenTriple.Fluctuation
