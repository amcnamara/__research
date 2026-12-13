import Std

namespace PrismAttachedPath

/-- On restoring an even path vertex with odds x/q between 1/4 and 1,
the Bernoulli variance is at least 4/25 if its neighbors are vacant. -/
theorem variance (x q : Int) (h : q ≤ 4*x) (k : x ≤ q) :
    4*((x+q)*(x+q)) ≤ 25*(x*q) := by
  have cross := Int.mul_nonneg (show 0 ≤ 4*x-q by omega) (show 0 ≤ 4*q-x by omega)
  have e : (4*x-q)*(4*q-x) =
      (4*(4*(x*q))-4*(x*x))-(4*(q*q)-x*q) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    congr 2 <;> ac_rfl
  have f : (x+q)*(x+q) = (x*x+x*q)+(x*q+q*q) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm q x]
  rw [e] at cross
  rw [f]
  omega

/-- The first factors V,W in the two-state path recursion. If the next
vertex is taken, the previous one had to be vacant. -/
theorem path_step (vacant taken weight : Nat) :
    (vacant+taken)+vacant*weight = (1+weight)*vacant+taken := by
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm weight vacant]
  omega

/-- Vacant and occupied counts for an endpoint tree. The second
pair has a specified terminal whose external neighbor may be occupied. -/
def counts (blocked : Bool) : Nat → Nat × Nat × Nat × Nat
  | 0 => (1, 1, 1, if blocked then 0 else 1)
  | h+1 =>
    let (a,b,c,d) := counts blocked h
    ((a+b)^5, a^5, (c+d)*(a+b)^4, c*a^4)

/-- For the marked edge the only occupied assignments are 01 and 10. -/
def joint (blocked : Bool) (h : Nat) : Nat × Nat :=
  let (a,b,c,d) := counts blocked h
  let wins := a*d+b*c
  (a*c+wins, wins)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem low (b : Bool) :
    100000 * (joint b 7).2 < 10232 * (joint b 7).1 := by
  cases b <;> decide

theorem high (b : Bool) :
    60253 * (joint b 8).1 < 100000 * (joint b 8).2 := by
  cases b <;> decide

/-- Exterior wirings enter only via their counts u,v at the one attachment.
    The comparison is deliberately weak to allow either count to vanish. -/
theorem weighted (u v a b c d : Nat) (h : a ≤ b) (k : c ≤ d) :
    u*a+v*c ≤ u*b+v*d :=
  Nat.add_le_add (Nat.mul_le_mul_left u h) (Nat.mul_le_mul_left v k)

/-- Replacing a child interval with a containing one preserves containment
    under both outward-rounded updates. Each endpoint uses the opposite child. -/
theorem product_contains (D x y l h X Y L H : Nat)
    (hD : 0 < D) (hx : X ≤ x) (hy : y ≤ Y) (hl : L ≤ l) (hh : h ≤ H) :
    X*D/(D+H) ≤ x*D/(D+h) ∧
    (y*D+D+l-1)/(D+l) ≤ (Y*D+D+L-1)/(D+L) := by
  constructor
  · have a := Nat.div_mul_le_self (X*D) (D+H)
    refine (Nat.le_div_iff_mul_le (show 0 < D+h by omega)).mpr ?_
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hh D))
      (Nat.le_trans a (Nat.mul_le_mul_right D hx))
  · let k := (Y*D+D+L-1)/(D+L)
    change _ ≤ k
    rw [Nat.div_le_iff_le_mul (show 0 < D+l by omega)]
    have b := (Nat.div_le_iff_le_mul (show 0 < D+L by omega)).mp
      (show (Y*D+D+L-1)/(D+L) ≤ k from Nat.le_refl _)
    have c := Nat.mul_le_mul_left k (Nat.add_le_add_left hl D)
    have d := Nat.mul_le_mul_right D hy
    omega

/-- A lost sector and thermal contamination can each spend at most 2^-16,
leaving half of the 21/200000 slack for the sampled comparison. -/
theorem lower_margin :
    4*200000 < 21*2^16 ∧ 60253-10232 = 50000+21 := by decide

/-- Half the finite two-end width plus thermal and dyadic rounding errors. -/
theorem upper_margin :
    5885952*4000*65536 + 2*11803207*(65536+4000) <
    11803207*2000*65536 := by decide

#print axioms variance
#print axioms path_step
#print axioms low
#print axioms high
#print axioms weighted
#print axioms product_contains
#print axioms lower_margin
#print axioms upper_margin

end PrismAttachedPath
