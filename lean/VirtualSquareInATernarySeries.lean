import TwoFilledColoursOnOnePureRow

namespace TernarySeries

open FormalAffinePC TwoFilledColours MvPolynomial

variable {σ K : Type} [Field K] {S : Set (MvPolynomial σ K)}
variable {p q D : MvPolynomial σ K}

theorem negRow {x : MvPolynomial σ K} (hx : Der S 3 x) : Der S 3 (-x) := by
  simpa only [neg_one_smul] using hx.scale (-1 : K)

theorem virtualProducts
    (hp : Aff p) (hq : Aff q) (hd : Aff D)
    (disj : Der S 3 (p*q))
    (fp : Der S 3 (p^3-p)) (fq : Der S 3 (q^3-q))
    (delta : Der S 3 (D + -(q*q) + p*p)) :
    Der S 3 (D*p+p) ∧ Der S 3 (D*q-q) ∧ Der S 3 (D*D-p*p-q*q) := by
  have room : (D + -(q*q) + p*p).totalDegree + 1 ≤ 3 := by
    apply Nat.add_le_add_right
    apply (totalDegree_add _ _).trans
    apply max_le _ (two hp hp)
    apply (totalDegree_add _ _).trans
    apply max_le ((affineDegree hd).trans (by decide))
    rw [totalDegree_neg]
    exact two hq hq
  have can : (p*q).totalDegree + 1 ≤ 3 := Nat.add_le_add_right (two hp hq) 1
  have u : Der S 3 (D*p+p) := by
    convert ((delta.byAffine room hp).add (negRow fp)).add
      (disj.byAffine can hq) using 1
    ring
  have v : Der S 3 (D*q-q) := by
    convert ((delta.byAffine room hq).add fq).add
      (negRow (disj.byAffine can hp)) using 1
    ring
  refine ⟨u,v,?_⟩
  have ur : (D*p+p).totalDegree + 1 ≤ 3 :=
    Nat.add_le_add_right ((totalDegree_add _ _).trans
      (max_le (two hd hp) ((affineDegree hp).trans (by decide)))) 1
  have vr : (D*q-q).totalDegree + 1 ≤ 3 := by
    rw [sub_eq_add_neg]
    apply Nat.add_le_add_right
    apply (totalDegree_add _ _).trans
    rw [totalDegree_neg]
    exact max_le (two hd hq) ((affineDegree hq).trans (by decide))
  convert ((delta.byAffine room hd).add (v.byAffine vr hq)).add
    (negRow (u.byAffine ur hp)) using 1
  ring

-- Only additions of established lines are needed here. The mean cancels
-- identically, before any field specialization.
theorem virtualSquare (h : MvPolynomial σ K)
    (disj : Der S 3 (p*q))
    (delta : Der S 3 (D + -(q*q) + p*p))
    (u : Der S 3 (D*p+p)) (v : Der S 3 (D*q-q))
    (s : Der S 3 (D*D-p*p-q*q)) :
    Der S 3 ((h+1-p-q+D)^2 -
      (h^2+1+4*q^2-4*q+2*h-2*h*p-2*h*q+2*h*D)) := by
  have a := ((disj.add delta).add (negRow u)).add (negRow v)
  convert s.add (a.add a) using 1
  ring

#print axioms virtualProducts
#print axioms virtualSquare

end TernarySeries
