import AffineSubstitutionInPolynomialCalculus
import Mathlib.Tactic.Ring

namespace TernarySquareMoment
open MvPolynomial FormalAffinePC

/-- One square definition suffices in the cubic system. In particular the
field equation of the additional name need not be supplied. -/
theorem moment
    {σ K : Type} [Field K] {S : Set (MvPolynomial σ K)}
    {a w : MvPolynomial σ K}
    (af : a ∈ Submodule.span K (insert 1 (Set.range X)))
    (wf : w ∈ Submodule.span K (insert 1 (Set.range X)))
    (defn : Der S 3 (a*a-w)) (trit : Der S 3 (a*a*a-a)) :
    Der S 3 (a*w-a) ∧ Der S 3 (w*w-w) ∧ Der S 3 (w*w*w-w) := by
  have bound (p q r : MvPolynomial σ K)
      (hp : p.totalDegree ≤ 1) (hq : q.totalDegree ≤ 1) (hr : r.totalDegree ≤ 1) :
      (p*q-r).totalDegree + 1 ≤ 3 := by
    have h : (p*q).totalDegree ≤ 2 := (totalDegree_mul p q).trans (Nat.add_le_add hp hq)
    rw [sub_eq_add_neg]
    have b := totalDegree_add (p*q) (-r)
    rw [totalDegree_neg] at b
    omega
  have da := affineDegree af
  have dw := affineDegree wf
  have y := defn.byAffine (bound a a w da da dw) af
  have z := defn.byAffine (bound a a w da da dw) wf
  have aw := Der.add trit (y.scale (-1 : K))
  rw [neg_one_smul, show a*a*a-a + -((a*a-w)*a) = a*w-a by ring] at aw
  have bb := Der.add (Der.add (aw.byAffine (bound a w a da dw da) af) defn)
    (z.scale (-1 : K))
  rw [neg_one_smul, show (a*w-a)*a + (a*a-w) + -((a*a-w)*w) = w*w-w by ring] at bb
  have ww := Der.add (bb.byAffine (bound w w w dw dw dw) wf) bb
  rw [show (w*w-w)*w + (w*w-w) = w*w*w-w by ring] at ww
  exact ⟨aw, bb, ww⟩

#print axioms moment
end TernarySquareMoment
