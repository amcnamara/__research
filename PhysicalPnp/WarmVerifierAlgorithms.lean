import PhysicalPnp.WarmPartitionAlgorithm
import PhysicalPnp.WarmPartitionDeterministic
import PhysicalPnp.WarmCoinSamplerNumberingCode

/-! Apply both positive-partition estimators to the original circuit's
unit-strength square lattice using its executable spin and bond numbering. -/

namespace PhysicalPnp.WarmVerifierAlgorithms

open LocalReferenceSpin (Formula)
open WarmCoinSamplerNumbering (network vertices bonds degree)

def total (F : Formula d) := Gibbs.partition (IsingTwoTrackVerifier.energy F) WarmPartitionEstimate.z
def approximate (F : Formula d) (k : ℕ) := WarmPartitionDeterministic.run (network F) (degree F) k
def sample (F : Formula d) (k : ℕ) := WarmPartitionAlgorithm.run (network F) k

theorem deterministic (F : Formula d) (k : ℕ) :
    let f := 1+1/((k:ℚ)+1)
    total F ≤ f*approximate F k ∧ approximate F k ≤ f*total F := by
  have h := WarmPartitionDeterministic.relative (network F) (degree F) k
  dsimp only at h
  rw [WarmCoinSamplerNumbering.partition_eq] at h
  exact h

theorem randomized (F : Formula d) (k : ℕ) :
    let f := 1+1/((k:ℚ)+1)
    WarmCoinSampler.mean (fun tape => if total F ≤ f*sample F k tape ∧ sample F k tape ≤ f*total F
      then (0:ℝ) else 1) ≤ 1/3 := by
  have h := WarmPartitionAlgorithm.confidence (network F) (WarmCoinSamplerNumbering.simple F) (degree F) k
  dsimp only at h
  rw [WarmCoinSamplerNumbering.partition_eq] at h
  exact h

/-- A single polynomial in the original word length, for any fixed polynomial
precision parameter, bounds the random bits offered to the whole estimator. -/
noncomputable def randomBitPolynomial (V : Machine) (w t k : Polynomial ℕ) :=
  let d := WarmCoinSamplerNumbering.countPolynomial V w t
  let r := 20*(d+1)*(k+1)
  let h := 4*r
  let steps := 7*d*(d+h)
  d*(3*(d+1)*r^2)*(steps*((steps+1+h)*(d+21)))

theorem raw_bits (V : Machine) (w t k : Polynomial ℕ) (x : Word) :
    let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
    WarmPartitionAlgorithm.bits (vertices F) (k.eval x.length) ≤ (randomBitPolynomial V w t k).eval x.length := by
  dsimp only
  let F := ParsimoniousCNF.verifierCNF V x (w.eval x.length) (t.eval x.length)
  let bound := (WarmCoinSamplerNumbering.countPolynomial V w t).eval x.length
  have hd : vertices F ≤ bound := (WarmCoinSamplerNumbering.verifier_counts V w t x).1
  apply (WarmPartitionAlgorithm.bit_bound (vertices F) _).trans
  simp only [randomBitPolynomial, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_ofNat, Polynomial.eval_one, WarmPartitionTrials.shots, WarmCoinSamplerPrefix.tapeCap,
    WarmPartitionEstimate.resolution]
  dsimp only [bound] at hd
  gcongr

end PhysicalPnp.WarmVerifierAlgorithms
