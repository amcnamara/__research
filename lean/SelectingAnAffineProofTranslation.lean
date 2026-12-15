import TwoFilledColoursOnOnePureRow

namespace SelectedAffineProof
open FormalAffinePC MvPolynomial TwoFilledColours

variable {σ τ K : Type} [Field K]

/-- Carry a selector through each actual source line, including products
    taken after a degree fall. No restriction on earlier proof length. -/
theorem weighted (S : Set (MvPolynomial σ K)) (T : Set (MvPolynomial τ K))
    (d : ℕ) (φ : MvPolynomial σ K →ₐ[K] MvPolynomial τ K)
    (affine : ∀ i, Aff (φ (X i)))
    {E : MvPolynomial τ K} (sel : Aff E)
    (axioms : ∀ p ∈ S, Der T (d+1) (E * φ p))
    {p : MvPolynomial σ K} (hp : Der S d p) : Der T (d+1) (E * φ p) := by
  induction hp with
  | zero => rw [map_zero,mul_zero]; exact .zero
  | axiomLine a _ => exact axioms _ a
  | add _ _ r s => rw [map_add,mul_add]; exact .add r s
  | scale a _ r => rw [map_smul,mul_smul_comm]; exact .scale a r
  | @times i q _ b r =>
    by_cases z : q = 0
    · rw [z,zero_mul,map_zero,mul_zero]; exact .zero
    rw [EditedHallLine.degreeProduct q (X i) z (X_ne_zero i),totalDegree_X] at b
    have hφ := imageDegree φ affine q
    have hE := affineDegree sel
    have hm := (totalDegree_mul E (φ q)).trans (Nat.add_le_add hE hφ)
    rw [map_mul,← mul_assoc]
    exact r.byAffine (by omega) (affine i)

/-- In the three possible translations, finish by adding the selector
    lines and subtracting their common total. -/
theorem allThree (T : Set (MvPolynomial τ K)) (d : ℕ)
    {a b c : MvPolynomial τ K}
    (tot : Der T d (a+b+c-1)) (ha : Der T d a) (hb : Der T d b) (hc : Der T d c) :
    Der T d 1 := by
  have h : Der T d (-(a+b+c-1)) := by
    simpa only [neg_one_smul] using tot.scale (-1 : K)
  convert ((ha.add hb).add hc).add h using 1
  ring

/-- Propagate (x-1)(y+1)=0 across one more site. The normalized step
    uses 2=-1, so the choice of order of subtraction matters. -/
theorem through {T : Set (MvPolynomial τ K)} {x y z : MvPolynomial τ K}
    (hx : Aff (x-1)) (hy : Aff (y-1)) (hy' : Aff (y+1)) (hz : Aff (z+1))
    (charThree : (3 : MvPolynomial τ K) = 0)
    (p : Der T 3 ((x-1)*(y+1))) (q : Der T 3 ((y-1)*(z+1))) :
    Der T 3 ((x-1)*(z+1)) := by
  have a := p.byAffine (Nat.add_le_add_right (two hx hy') 1) hz
  have b := q.byAffine (Nat.add_le_add_right (two hy hz) 1) hx
  have u : Der T 3 (-((x-1)*(y+1)*(z+1))) := by
    simpa only [neg_one_smul] using a.scale (-1 : K)
  convert b.add u using 1
  calc
    _ = (y-1)*(z+1)*(x-1) + -((x-1)*(y+1)*(z+1)) + 3*((x-1)*(z+1)) := by ring
    _ = _ := by rw [charThree, zero_mul, add_zero]

#print axioms weighted
#print axioms allThree
#print axioms through
end SelectedAffineProof
