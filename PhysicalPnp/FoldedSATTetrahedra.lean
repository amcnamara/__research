import PhysicalPnp.FoldedSATMeshFiles

/-! Restriction of an exact three-dimensional piecewise-affine field to
the horizontal line through the cube center. A tetrahedral interpolant
with m cells gives m affine formulas for the first component there. -/

namespace PhysicalPnp.FoldedSAT.Affine

open RobustWitness (Formula)
open CubeFaceZero
open RobustRibbon (Interval)

noncomputable section

private def axis (t : Interval) : Cube 3 :=
  ⟨![t.val,1/2,1/2],by
    constructor <;> intro i <;> fin_cases i
    · exact t.2.1
    · norm_num
    · norm_num
    · exact t.2.2
    · norm_num
    · norm_num⟩

/-- Every exact piecewise-affine 3D table satisfies this covering property
for its first output component. It permits arbitrary overlaps and selectors. -/
def CoversCube (F : Formula n) (a : Fin m → Fin 3 → ℝ) (b : Fin m → ℝ) :=
  ∀ x : Cube 3, ∃ j, device F x 0 = (∑ i, a j i*x.val i)+b j

private theorem restrict (F : Formula n) (a : Fin m → Fin 3 → ℝ) (b : Fin m → ℝ)
    (covered : CoversCube F a b) (t : Interval) :
    ∃ j, signal F t.val = a j 0*t.val+(a j 1/2+a j 2/2+b j) := by
  obtain ⟨j,h⟩ := covered (axis t)
  refine ⟨j,?_⟩
  rw [Fin.sum_univ_three] at h
  change signal F t.val = a j 0*t.val+a j 1*(1/2)+a j 2*(1/2)+b j at h
  linarith

theorem cells (F : Formula n) (a : Fin m → Fin 3 → ℝ) (b : Fin m → ℝ)
    (covered : CoversCube F a b) : Fintype.card {s : Fin n → Bool // F.eval s = true} ≤ m :=
  model_count F (fun j => a j 0) (fun j => a j 1/2+a j 2/2+b j) (restrict F a b covered)

theorem raw_cells (n : ℕ) (a : Fin m → Fin 3 → ℝ) (b : Fin m → ℝ)
    (covered : CoversCube (RobustWitness.load (MeshFiles.file n)).source a b) : 2^n ≤ m :=
  MeshFiles.pieces n _ _ (restrict _ a b covered)

end
end PhysicalPnp.FoldedSAT.Affine
