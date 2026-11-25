import PhysicalPnp.FoldedSATProbeDecision

/-! Sharp expected baseline cost at two-thirds correctness. Select
uniformly between immediate yes, immediate no and the exact center scan. -/

namespace PhysicalPnp.FoldedSAT.Probe

open CubeFaceZero
open ProbeFiles (Signs)
open UniqueProbeTranscript (Tree Mixture indicator)

noncomputable section

def mixed (k : ℕ) : Mixture (Fin 3) (Cube 3) Response ℝ where
  weight _ := 1/3
  nonneg _ := by norm_num
  mass := by rw [Fin.sum_univ_three]; norm_num
  tree := ![Tree.leaf true, Tree.leaf false, reader k]

theorem mixed_accuracy (s : Signs (n+1)) (b : Bool) :
    (mixed (n+1)).accept (fromFile (ProbeFiles.word s b)) = if b then 2/3 else 1/3 := by
  rw [Mixture.accept,Fin.sum_univ_three]
  change 1/3*indicator true + 1/3*indicator false +
    1/3*indicator ((reader (n+1)).run (fromFile (ProbeFiles.word s b)))=_
  rw [reader_files n s b]
  cases b <;> norm_num [indicator]

theorem mixed_cost (s : Signs (n+1)) :
    (mixed (n+1)).expected (fromFile (ProbeFiles.word s false)) = (2:ℝ)^(n+1)/3 := by
  rw [Mixture.expected,Fin.sum_univ_three]
  change 1/3*(0:ℕ) + 1/3*(0:ℕ) +
    (1/3:ℝ)*((reader (n+1)).cost (fromFile (ProbeFiles.word s false)) : ℕ)=_
  rw [exact_cost]
  push_cast
  ring

end
end PhysicalPnp.FoldedSAT.Probe
