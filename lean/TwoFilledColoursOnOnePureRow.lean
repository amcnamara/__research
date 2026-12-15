import AffineSubstitutionInPolynomialCalculus
import Mathlib.Tactic.Ring

namespace TwoFilledColours

open MvPolynomial FormalAffinePC

variable {σ K : Type} [Field K]
def Aff (x : MvPolynomial σ K) := x ∈ Submodule.span K (insert 1 (Set.range X))

theorem comp {x : MvPolynomial σ K} (hx : Aff x) : Aff (1-x) := by
  exact Submodule.sub_mem _ (Submodule.subset_span (Set.mem_insert 1 _)) hx

theorem two {x y : MvPolynomial σ K} (hx : Aff x) (hy : Aff y) : (x*y).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (affineDegree hx) (affineDegree hy))

theorem three {x y z : MvPolynomial σ K} (hx : Aff x) (hy : Aff y) (hz : Aff z) :
    (x*y*z).totalDegree + 1 ≤ 4 :=
  Nat.add_le_add_right ((totalDegree_mul _ _).trans (Nat.add_le_add (two hx hy)
    (affineDegree hz))) 1

theorem mult {S : Set (MvPolynomial σ K)} {x y z : MvPolynomial σ K} (hx : Aff x) (hy : Aff y) (hz : Aff z)
    (p : Der S 4 (x*y)) : Der S 4 (x*y*z) :=
  p.byAffine ((Nat.add_le_add_right (two hx hy) 1).trans (by decide)) hz

/-- Use the first clash to lower the degree before multiplying by y. -/
theorem last {S : Set (MvPolynomial σ K)} {x y a b c : MvPolynomial σ K} (hx : Aff x) (hy : Aff y)
    (ha : Aff a) (hb : Aff b) (hc : Aff c)
    (row : Der S 4 ((1-a)*(1-b)*(1-c)))
    (xa : Der S 4 (x*a)) (yb : Der S 4 (y*b)) : Der S 4 (x*y*(1-c)) := by
  have t := row.byAffine (three (comp ha) (comp hb) (comp hc)) hx
  have r := (mult hx ha (comp hb) xa).byAffine (three hx ha (comp hb)) (comp hc)
  have low : Der S 4 (x*(1-b)*(1-c)) := by
    convert t.add r using 1
    ring
  have u := low.byAffine (three hx (comp hb) (comp hc)) hy
  have v := (mult hy hb hx yb).byAffine (three hy hb hx) (comp hc)
  convert u.add v using 1
  ring

/-- Two remaining rows cannot both use the last place. This is a
    derivation at the formal cap, including all temporary products. -/
theorem pair {S : Set (MvPolynomial σ K)} {x y a b c d e f : MvPolynomial σ K}
    (hx : Aff x) (hy : Aff y) (ha : Aff a) (hb : Aff b)
    (hc : Aff c) (hd : Aff d) (he : Aff e) (hf : Aff f)
    (r : Der S 4 ((1-a)*(1-b)*(1-c))) (s : Der S 4 ((1-d)*(1-e)*(1-f)))
    (xa : Der S 4 (x*a)) (yb : Der S 4 (y*b)) (xd : Der S 4 (x*d))
    (ye : Der S 4 (y*e)) (cf : Der S 4 (c*f)) : Der S 4 (x*y) := by
  have u := last hx hy ha hb hc r xa yb
  have v := last hx hy hd he hf s xd ye
  have w := (mult hc hf hx cf).byAffine (three hc hf hx) hy
  have t := u.byAffine (three hx hy (comp hc)) hf
  convert (t.add w).add v using 1
  ring

#print axioms TwoFilledColours.last
#print axioms TwoFilledColours.pair

end TwoFilledColours
