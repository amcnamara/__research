import TwoFilledColoursOnOnePureRow

namespace MissingTerminalPair

open MvPolynomial FormalAffinePC TwoFilledColours

variable {σ K : Type} [Field K]

theorem step {S : Set (MvPolynomial σ K)} {x y z : MvPolynomial σ K}
    (hx : Aff x) (hy : Aff y) (hz : Aff z)
    (a : Der S 3 (x*y) ∨ Der S 3 (y*z)) : Der S 3 (x*y*z) := by
  rcases a with a | a
  · exact a.byAffine (Nat.add_le_add_right (two hx hy) 1) hz
  · convert a.byAffine (Nat.add_le_add_right (two hy hz) 1) hx using 1
    ring

/-- A rejected pair can be forwarded through a total three-colour
    reading without an accumulating degree charge. -/
theorem splice {S : Set (MvPolynomial σ K)} {x y z u v : MvPolynomial σ K}
    (hx : Aff x) (hy : Aff y) (hz : Aff z) (hu : Aff u) (hv : Aff v)
    (row : Der S 3 (y+u+v-1))
    (a : Der S 3 (x*y) ∨ Der S 3 (y*z))
    (b : Der S 3 (x*u) ∨ Der S 3 (u*z))
    (c : Der S 3 (x*v) ∨ Der S 3 (v*z)) : Der S 3 (x*z) := by
  have line : Aff (y+u+v-1) :=
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ hy hu) hv)
      (Submodule.subset_span (Set.mem_insert 1 _))
  have r := row.byAffine ((Nat.add_le_add_right (affineDegree line) 1).trans (by decide)) hx
  have t := r.byAffine (Nat.add_le_add_right (two line hx) 1) hz
  have neg := t.scale (-1 : K)
  rw [neg_one_smul] at neg
  convert (((step hx hy hz a).add (step hx hu hz b)).add (step hx hv hz c)).add neg using 1
  ring

#print axioms MissingTerminalPair.splice

end MissingTerminalPair
