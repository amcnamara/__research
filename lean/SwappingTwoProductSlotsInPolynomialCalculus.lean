import MeasuredBinaryConflict

namespace ExchangeMeasuredProducts

open FormalAffinePC MvPolynomial

variable {σ K : Type} [Field K]
def Aff (p : MvPolynomial σ K) := p ∈ Submodule.span K (insert 1 (Set.range X))

private theorem difference {S : Set (MvPolynomial σ K)}
    {a b : MvPolynomial σ K} (u : Der S 3 a) (v : Der S 3 b) :
    Der S 3 (a-b) := by
  simpa [sub_eq_add_neg] using Der.add u (v.scale (-1 : K))

private theorem room {x A i : MvPolynomial σ K}
    (hx : Aff x) (hA : Aff A) (hi : Aff i) :
    (x - A*i).totalDegree + 1 ≤ 3 := by
  have r := totalDegree_sub x (A*i)
  have t := (totalDegree_mul A i).trans (Nat.add_le_add (affineDegree hA) (affineDegree hi))
  have s := affineDegree hx
  omega

private theorem short {a b c d : MvPolynomial σ K}
    (ha : Aff a) (hb : Aff b) (hc : Aff c) (hd : Aff d) :
    (a*b-c*d).totalDegree ≤ 2 := by
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_mul _ _).trans (Nat.add_le_add (affineDegree ha) (affineDegree hb)))
    ((totalDegree_mul _ _).trans (Nat.add_le_add (affineDegree hc) (affineDegree hd))))

/-- The middle subtraction falls to degree two before multiplication by A. -/
theorem swap
    {σ K : Type} [Field K] {S : Set (MvPolynomial σ K)}
    {A B i j Ai Aj Bi Bj : MvPolynomial σ K}
    (hA : Aff A) (hB : Aff B) (hi : Aff i) (hj : Aff j)
    (hAi : Aff Ai) (hAj : Aff Aj) (hBi : Aff Bi) (hBj : Aff Bj)
    (ai : FormalAffinePC.Der S 3 (Ai-A*i)) (aj : FormalAffinePC.Der S 3 (Aj-A*j))
    (bi : FormalAffinePC.Der S 3 (Bi-B*i)) (bj : FormalAffinePC.Der S 3 (Bj-B*j)) :
    FormalAffinePC.Der S 3 (Ai*Bj-Aj*Bi) := by
  have carry := difference (bj.byAffine (room hBj hB hj) hi)
    (bi.byAffine (room hBi hB hi) hj)
  rw [show (Bj-B*j)*i-(Bi-B*i)*j = i*Bj-j*Bi by ring] at carry
  have right := carry.byAffine (Nat.add_le_add_right (short hi hBj hj hBi) 1) hA
  have left := difference (ai.byAffine (room hAi hA hi) hBj)
    (aj.byAffine (room hAj hA hj) hBi)
  have h := Der.add left right
  rw [show (Ai-A*i)*Bj-(Aj-A*j)*Bi+(i*Bj-j*Bi)*A = Ai*Bj-Aj*Bi by ring] at h
  exact h

/-- Reordering one pair in a longer product consumes only the two slots,
with a floor of three, because the completed exchange is quadratic. -/
theorem context {S : Set (MvPolynomial σ K)} {a b c d : MvPolynomial σ K}
    (ha : Aff a) (hb : Aff b) (hc : Aff c) (hd : Aff d)
    (p : Der S 3 (a*b-c*d)) (L : List (MvPolynomial σ K)) (h : ∀ x ∈ L, Aff x) :
    Der S (max 3 (2+L.length)) ((a*b-c*d)*L.prod) := by
  exact MeasuredBinaryConflict.guardLine L h (p.raise (le_max_left _ _))
    ((Nat.add_le_add_right (short ha hb hc hd) _).trans (le_max_right _ _))

#print axioms swap
#print axioms context
end ExchangeMeasuredProducts
