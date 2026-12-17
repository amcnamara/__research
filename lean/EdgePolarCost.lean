import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-!
Local linear deductions in the edge-polar rank comparison. The row is
r_ij = u_j b_i - u_i b_j (in characteristic two the sign is positive).
Proofs are in a cap-four line space. No closure under multiplication of
arbitrary derived rows is assumed.
-/

namespace EdgePolarCost
variable {K X : Type} [Field K]

structure Space (K X : Type) [Field K] where
  aff : Submodule K (X → K)
  low : Submodule K (X → K)
  line : Submodule K (X → K)
  one : (1 : X → K) ∈ aff
  cubic : ∀ f ∈ aff, ∀ g ∈ aff, ∀ h ∈ aff, f * g * h ∈ low
  act : ∀ f ∈ aff, ∀ g ∈ low, g ∈ line → f * g ∈ line

variable (S : Space K X)
  {u v w p q b c d e : X → K}

theorem pair (hu : u ∈ S.aff) (hv : v ∈ S.aff) : u*v ∈ S.low := by
  simpa only [mul_one] using S.cubic u hu v hv 1 S.one

theorem linear (hu : u ∈ S.aff) : u ∈ S.low := by
  simpa only [mul_one] using pair S hu S.one

/-- Once r_ij has one nonzero entry, its row forbids the double zero. -/
theorem cover (hu : u ∈ S.aff) (hv : v ∈ S.aff) (hp : p ∈ S.aff) (hq : q ∈ S.aff)
    (iu : u*u = u) (iv : v*v = v)
    (first : 1 - (v*p - u*q) ∈ S.line) : (1-u)*(1-v) ∈ S.line := by
  have gu := S.aff.sub_mem S.one hu
  have gv := S.aff.sub_mem S.one hv
  have m := S.act _ gv _ (S.low.sub_mem (linear S S.one)
    (S.low.sub_mem (pair S hv hp) (pair S hu hq))) first
  have sm : (1-v) * (1 - (v*p - u*q)) ∈ S.low := by
    rw [mul_sub, mul_one, mul_sub, ← mul_assoc, ← mul_assoc]
    exact S.low.sub_mem (linear S gv)
      (S.low.sub_mem (S.cubic _ gv _ hv _ hp) (S.cubic _ gv _ hu _ hq))
  have e : (1-u)*((1-v)*(1-(v*p-u*q))) = (1-u)*(1-v) := by
    calc
      _ = (1-u)*(1-v) + (v*v-v)*((1-u)*p) - (u*u-u)*((1-v)*q) := by ring
      _ = _ := by rw [iu,iv,sub_self,sub_self,zero_mul,zero_mul,add_zero,sub_zero]
  exact e ▸ S.act _ gu _ sm m

/-- Every coordinate of that nonzero row equals b_i when u_i is zero. -/
theorem incident (hu : u ∈ S.aff) (hv : v ∈ S.aff) (hb : b ∈ S.aff) (hc : c ∈ S.aff)
    (he : e ∈ S.aff) (iu : u*u = u) (both : (1-u)*(1-v) ∈ S.line)
    (eqn : v*b-u*c-e ∈ S.line) : (1-u)*(b-e) ∈ S.line := by
  have gu := S.aff.sub_mem S.one hu
  have gv := S.aff.sub_mem S.one hv
  have m := S.act _ gu _ (S.low.sub_mem
    (S.low.sub_mem (pair S hv hb) (pair S hu hc)) (linear S he)) eqn
  have k := S.act _ hb _ (pair S gu gv) both
  have z : (1-u)*(v*b-u*c-e) + b*((1-u)*(1-v)) = (1-u)*(b-e) := by
    calc
      _ = (1-u)*(b-e)+(u*u-u)*c := by ring
      _ = _ := by rw [iu,sub_self,zero_mul,add_zero]
  exact z ▸ S.line.add_mem m k

theorem distinct (x : (1-u)*(b-0) ∈ S.line) (y : (1-u)*(b-1) ∈ S.line) :
    1-u ∈ S.line := by
  have z : (1-u)*(b-0) - (1-u)*(b-1) = 1-u := by ring
  exact z ▸ S.line.sub_mem x y

/-- A path through vertices already fixed to one. Apply a linear
    functional taking the first edge label to one and all other forest
    labels to zero. The interior equations telescope to p-q. The final
    edge relation then forces the value of the second endpoint. -/
theorem path (hu : u ∈ S.aff) (hv : v ∈ S.aff) (hp : p ∈ S.aff)
    (hq : q ∈ S.aff) (hb : b ∈ S.aff) (hc : c ∈ S.aff)
    (left : b-u*p-1 ∈ S.line) (middle : p-q ∈ S.line)
    (right : v*q-c ∈ S.line) (extra : v*b-u*c-e ∈ S.line) :
    v-e ∈ S.line := by
  have ml := S.act _ hv _ (S.low.sub_mem
    (S.low.sub_mem (linear S hb) (pair S hu hp)) (linear S S.one)) left
  have mx := S.aff.sub_mem hp hq
  have mm := S.act _ hu _ (pair S hv mx) (S.act _ hv _ (linear S mx) middle)
  have mr := S.act _ hu _ (S.low.sub_mem (pair S hv hq) (linear S hc)) right
  have z : (v*b-u*c-e) - (v*(b-u*p-1) + u*(v*(p-q)) + u*(v*q-c)) = v-e := by ring
  exact z ▸ S.line.sub_mem extra (S.line.add_mem (S.line.add_mem ml mm) mr)

/-- The same coefficients from the path work when the b's are replaced
    by arbitrary coordinates of the derivative columns. -/
theorem telescope :
    v*b-u*c = v*(b-u*p) + u*v*(p-q) + u*(v*q-c) := by ring

#print axioms cover
#print axioms incident
#print axioms distinct
#print axioms path
#print axioms telescope

end EdgePolarCost
