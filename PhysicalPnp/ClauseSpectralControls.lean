import PhysicalPnp.ClauseSpectralCount
import PhysicalPnp.BinaryFormulaImprovement
import PhysicalPnp.SpectralRawSearch

/-! Compare global moment search to the first-pair rule on the same CNF.
The counter distinguishes an exact zero from insufficient information. -/

namespace PhysicalPnp.ClauseSpectralControls

open LocalReferenceSpin (Formula)
open ClauseSpectralSearch (witness)
open ClauseSpectralCount (count)

def answer (F : Formula n) (d : ℕ) : Option (Vector Bool n) :=
  (witness F d).map Vector.ofFn

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem previous_miss : let F := BinaryFormulaImprovement.missed
    BinaryFormulaImprovement.assignment F=none ∧ answer F 0=none ∧
    answer F 1=some #v[false,false,true] ∧ count F 0=none ∧ count F 1=some 1 := by
  decide +kernel

/-- Exactly one of these eight strict three-literal clauses is false on
each assignment. No Boolean setting satisfies all of them. -/
def all_forbidden : Formula 3 :=
  (List.finRange 8).map fun k =>
    [(0,k.val.testBit 0),(1,k.val.testBit 1),(2,k.val.testBit 2)]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem zero_at_first_level : count all_forbidden 0=some 0 ∧ answer all_forbidden 0=none := by
  decide +kernel

theorem stable_reference (mask : IsingTwoTrackVerifier.State all_forbidden) :
    0≤IsingImprovement.weight all_forbidden mask :=
  ClauseSpectralCount.certified_no all_forbidden 0 zero_at_first_level.1 mask

end PhysicalPnp.ClauseSpectralControls
