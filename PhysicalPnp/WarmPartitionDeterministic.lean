import PhysicalPnp.WarmCavityGraphPinned
import PhysicalPnp.WarmCoinSamplerPrefixGibbs

/-! Approximate a positive signed-graph partition sum by deterministic
integer cavity messages for each successively pinned spin. -/

namespace PhysicalPnp.WarmPartitionDeterministic

open WarmCoinSamplerPrefix (pins target)
open WarmPartitionEstimate (probabilities resolution z)

abbrev Graph (d m : ℕ) := SignedCut.Network (Fin d) (Fin m)
abbrev Degree (G : Graph d m) := ∀ v, (GibbsPatterns.neighbors G v).card ≤ 4

def weights (G : Graph d m) (degree : Degree G) (k : ℕ) (i : Fin d) :=
  WarmCavityGraph.evaluate (WarmCavityGraph.pinnedGraph G (pins i) (fun _=>false))
    (fun j => (WarmCavityGraph.pinned_degree G (pins i) (fun _=>false) j).trans (degree _))
    (target i) (WarmCavityMessages.levels (resolution d k))

def row (G : Graph d m) (degree : Degree G) (k : ℕ) (i : Fin d) : ℚ :=
  let w := weights G degree k i
  (w.1:ℚ)/(w.1+w.2)

def run (G : Graph d m) (degree : Degree G) (k : ℕ) :=
  WarmPartitionEstimate.estimate (SignedCut.energy G) (row G degree k)

theorem correct_row (G : Graph d m) (degree : Degree G) (k : ℕ) (i : Fin d) :
    |row G degree k i - probabilities d (SignedCut.energy G) i| ≤ 1/(resolution d k:ℚ) := by
  have hg := WarmCavityGraph.pinned_error G degree (pins i) (fun _=>false) (target i)
    (resolution d k) (WarmPartitionEstimate.resolution_pos ..)
  have id : GibbsPatterns.probability (WarmIsingInfluence.pinnedEnergy G (pins i) (fun _=>false)) (3/4:ℚ)
      (fun x=>x (target i)=false) = probabilities d (SignedCut.energy G) i := by
    apply Eq.trans _ (WarmCoinSamplerPrefix.prefix_occupation d (SignedCut.energy G) i)
    simp only [GibbsPatterns.probability, GibbsPatterns.mass, WarmCoinSamplerPrefix.occupation,
      Gibbs.partition, if_true, WarmIsingInfluence.pinnedEnergy, z]
  rw [id] at hg
  exact hg

theorem relative (G : Graph d m) (degree : Degree G) (k : ℕ) :
    let f := 1+1/((k:ℚ)+1)
    let value := Gibbs.partition (SignedCut.energy G) z
    value ≤ f * run G degree k ∧ run G degree k ≤ f * value :=
  WarmPartitionEstimate.stable _ (WarmPartitionEstimate.bounded_network G degree) k _ (correct_row G degree k)

/-- Direct integer pair for the final result. The numerator and denominator
can be multiplied successively without reducing any intermediate fractions. -/
def integers (G : Graph d m) (degree : Degree G) (k : ℕ) : ℕ × ℕ :=
  let e := SignedCut.energy G (fun _=>false)
  let w := weights G degree k
  (3^e * ∏ i, ((w i).1+(w i).2), 4^e * ∏ i, (w i).1)

theorem integer_readout (G : Graph d m) (degree : Degree G) (k : ℕ) :
    let record := integers G degree k
    run G degree k = (record.1:ℚ)/record.2 := by
  simp only [run, WarmPartitionEstimate.estimate, row, integers, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_prod, Nat.cast_add, Finset.prod_div_distrib, z, div_pow]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end PhysicalPnp.WarmPartitionDeterministic
