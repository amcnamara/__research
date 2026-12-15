import TwoFilledColoursOnOnePureRow

namespace AlternatingAffineCoefficients

open FormalAffinePC MvPolynomial TwoFilledColours

variable {σ K : Type} [Field K] {S : Set (MvPolynomial σ K)}

private theorem small {A B T : MvPolynomial σ K}
    (a : Aff A) (b : Aff B) (t : Aff T) : (B - A*T).totalDegree + 1 ≤ 3 := by
  have u := totalDegree_sub B (A*T)
  have v := affineDegree b
  have w := two a t
  omega

private theorem negLine {p : MvPolynomial σ K} (r : Der S 3 p) : Der S 3 (-p) := by
  simpa only [neg_one_smul] using r.scale (-1 : K)

/-- Replace the coefficient by its product with a unit, without ever
    multiplying a cubic by that unit. -/
theorem step {A B T x y : MvPolynomial σ K}
    (a : Aff A) (b : Aff B) (t : Aff T)
    (u : Aff (x+T)) (v : Aff (x-T)) (w : Aff (y+T))
    (charThree : (3 : MvPolynomial σ K) = 0)
    (coef : Der S 3 (B - A*T)) (r : Der S 3 (A*(x+T))) (s : Der S 3 ((x-T)*(y+T))) :
    Der S 3 (B*(y+T)) := by
  have l := coef.byAffine (small a b t) w
  have m := s.byAffine (Nat.add_le_add_right (two v w) 1) a
  have n := r.byAffine (Nat.add_le_add_right (two a u) 1) w
  convert (l.add m).add (negLine n) using 1
  calc
    _ = (B-A*T)*(y+T)+(x-T)*(y+T)*A + -(A*(x+T)*(y+T)) +
        3*(A*T*(y+T)) := by ring
    _ = _ := by rw [charThree, zero_mul, add_zero]

/-- The reverse coefficient equation is available at the same cap. -/
theorem back {A B T : MvPolynomial σ K}
    (a : Aff A) (b : Aff B) (t : Aff T)
    (coef : Der S 3 (B-A*T)) (unit : Der S 3 (T*T-1)) :
    Der S 3 (A-B*T) := by
  have p := coef.byAffine (small a b t) t
  have q : (T*T-1).totalDegree + 1 ≤ 3 := by
    have v := totalDegree_sub (T*T) (1 : MvPolynomial σ K)
    rw [totalDegree_one] at v
    have h := two t t
    omega
  convert negLine (p.add (unit.byAffine q a)) using 1
  ring

#print axioms step
#print axioms back

end AlternatingAffineCoefficients
