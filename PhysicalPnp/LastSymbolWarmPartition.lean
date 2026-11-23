import PhysicalPnp.WarmCableBand
import PhysicalPnp.WarmGaugeCyclesBounds
import PhysicalPnp.WarmVerifierAlgorithms
import PhysicalPnp.LastSymbolReadout

/-! The same positive reading approximates the actual warm total on two
raw inputs with opposite decisions, at a much finer tolerance than a
constant factor. Only the common routing order enters the reading. -/

namespace PhysicalPnp.LastSymbolWarmPartition

open LastSymbolControl (input formula)
open IsingTwoTrackVerifier (order)

abbrev F (b : Bool) (n : ℕ) := formula (input b n)
def signs (b : Bool) (n : ℕ) := IsingListPatch.cableSign (IsingTwoTrackVerifier.source (F b n))

def reading (n : ℕ) := WarmPatchElimination.reference (order (F true n))

theorem same (b : Bool) (n : ℕ) : order (F b n) = order (F true n) :=
  LastSymbolControl.same_order _ _ (by simp)

theorem size (b : Bool) (n : ℕ) : 640*(n+1)^2 ≤ order (F b n) := by
  simpa [F] using LastSymbolReadout.input_scale (input b n)

theorem same_meter (b : Bool) (n : ℕ) :
    let R := 1+(1/2:ℚ)^(640*(n+1)^2)
    reading n ≤ R*WarmVerifierAlgorithms.total (F b n) ∧
      WarmVerifierAlgorithms.total (F b n) ≤ R*reading n := by
  let N := order (F b n)
  have lower : 640*(n+1)^2 ≤ N := size b n
  have pos : 0 < N := lt_of_lt_of_le (by positivity) lower
  have exactBand := WarmCableBand.sign_blind (signs b n) pos
  have eq : reading n = WarmPatchElimination.reference N := congrArg WarmPatchElimination.reference (same b n).symm
  let total := WarmVerifierAlgorithms.total (F b n)
  change WarmPatchElimination.reference N ≤ (1+(1/2:ℚ)^N)*total ∧ total ≤ (1+(1/2:ℚ)^N)*WarmPatchElimination.reference N at exactBand
  have eps := pow_le_pow_of_le_one (by norm_num : (0:ℚ)≤1/2) (by norm_num : (1/2:ℚ)≤1) lower
  have good : 0 < total := Gibbs.partition_pos _ (by norm_num)
  rw [eq]
  exact ⟨exactBand.1.trans (mul_le_mul_of_nonneg_right (add_le_add_left eps 1) good.le),
    exactBand.2.trans (mul_le_mul_of_nonneg_right (add_le_add_left eps 1) (WarmPatchElimination.reference_pos N).le)⟩

theorem hundred_bits :
    let R := 1+(1/2:ℚ)^6400000
    (Fintype.card (ParsimoniousCNF.Models (F false 99)) = 0 ∧
      Fintype.card (ParsimoniousCNF.Models (F true 99)) = 1) ∧
    ∃ r : ℚ, 0 < r ∧ ∀ b : Bool, r ≤ R*WarmVerifierAlgorithms.total (F b 99) ∧
      WarmVerifierAlgorithms.total (F b 99) ≤ R*r := by
  refine ⟨⟨?_,?_⟩, reading 99, WarmPatchElimination.reference_pos _, ?_⟩
  · simp [F,LastSymbolControl.models]
  · simp [F,LastSymbolControl.models]
  · intro b
    have h := same_meter b 99
    dsimp only at h
    rw [show 640 * (99+1)^2 = 6400000 by decide] at h
    exact h

/-- Summing over the unrestricted patch spins cancels every term with a
single selected cable. The common reference is correspondingly closer. -/
theorem hundred_bit_relative_signal (b : Bool) :
    |WarmVerifierAlgorithms.total (F b 99) / reading 99 - 1| ≤ (1/2:ℚ)^38400000 := by
  let N := order (F b 99)
  have eq : reading 99 = WarmPatchElimination.reference N := congrArg WarmPatchElimination.reference (same b 99).symm
  have first := WarmGaugeCycles.common (signs b 99)
  have second := pow_le_pow_left₀ (WarmGaugeCycles.total_nonneg N) (WarmGaugeCycles.total_scale N) 2
  have lower : 6400000 ≤ N := size b 99
  have exponent : 38400000 ≤ 6*N := by omega
  rw [eq]
  apply first.trans (second.trans _)
  rw [pow_two,←mul_pow,show (1/8:ℚ)*(1/8)=(1/2)^6 by norm_num,←pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) exponent

end PhysicalPnp.LastSymbolWarmPartition
