import TwoFilledColoursOnOnePureRow

namespace OneColourAtATernaryLink
open FormalAffinePC TwoFilledColours MvPolynomial

variable {σ K : Type} [Field K] {S : Set (MvPolynomial σ K)}

theorem opposite {x : MvPolynomial σ K} {d : ℕ} (a : Der S d x) : Der S d (-x) := by
  simpa only [neg_one_smul] using a.scale (-1 : K)

-- The Boolean equation for an imported option requires no fourth power.
theorem recoverOption {x t : MvPolynomial σ K} (hx : Aff x) (ht : Aff t)
    (relation : Der S 3 (t + x*x - 1)) (fieldRow : Der S 3 (x^3 - x)) :
    Der S 3 (x*t) ∧ Der S 3 (t*t-t) := by
  have room : (t + x*x - 1).totalDegree + 1 ≤ 3 := by
    apply Nat.add_le_add_right
    rw [sub_eq_add_neg]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_add _ _).trans (max_le ((affineDegree ht).trans (by decide))
        (two hx hx))
    · rw [totalDegree_neg]
      simp
  have xt : Der S 3 (x*t) := by
    convert (relation.byAffine room hx).add (opposite fieldRow) using 1
    ring
  refine ⟨xt,?_⟩
  have r := xt.byAffine (Nat.add_le_add_right (two hx ht) 1) hx
  convert (relation.byAffine room ht).add (opposite r) using 1
  ring

-- y and z carry the nonzero colours relative to the desired reading.
theorem importOption {t y z : MvPolynomial σ K} (hy : Aff y) (hz : Aff z)
    (total : Aff (t+y+z-1)) (row : Der S 2 (t+y+z-1))
    (ty : Der S 2 (t*y)) (tz : Der S 2 (t*z)) (yz : Der S 2 (y*z)) :
    Der S 2 (t+(y-z)*(y-z)-1) := by
  have r := Nat.add_le_add_right (affineDegree total) 1
  have a := ((row.byAffine r hy).add (opposite ty)).add (opposite yz)
  have b := ((row.byAffine r hz).add (opposite tz)).add (opposite yz)
  convert ((row.add a).add b).add (opposite (yz.add yz)) using 1
  ring

#print axioms recoverOption
#print axioms importOption
end OneColourAtATernaryLink
