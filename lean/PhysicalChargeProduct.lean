import Std

/-!
A ternary port D forbids the all-one indicator tuple. Group its seven
binary record masses by the first two coordinates. The last group is a
single physical label. The hypotheses use *tested* first and second bits.
-/
namespace PhysicalChargeProduct

theorem tag (a b m00 m01 m10 m11 : Bool)
    (tot : (m00 ^^ m01 ^^ m10 ^^ m11) = true)
    (c00 : m00 = true → a = false ∧ b = false)
    (c01 : m01 = true → a = false ∧ b = true)
    (c10 : m10 = true → a = true ∧ b = false)
    (c11 : m11 = true → a = true ∧ b = true) :
    m11 = (a && b) := by
  decide +revert

-- The input list stores pairs (B_j, D_j). One global Boolean assignment
-- satisfies all the local gate identities, even on arbitrarily long lists.
theorem products (a : Bool) (xs : List (Bool × Bool))
    (gates : ∀ x ∈ xs, x.2 = (a && x.1)) :
    (xs.map fun x => x.2.toNat).sum =
        a.toNat * (xs.map fun x => x.1.toNat).sum := by
  induction xs with
  | nil => simp
  | cons h t ih =>
    have h1 := gates h (by simp)
    have ht := ih (fun x hx => gates x (by simp [hx]))
    simp only [List.map_cons, List.sum_cons, ht, h1, Nat.mul_add]
    cases a <;> simp

theorem partition (a : Bool) (xs : List (Bool × Bool))
    (gates : ∀ x ∈ xs, x.2 = (a && x.1))
    (one : (xs.map fun x => x.1.toNat).sum = 1) :
    (xs.map fun x => x.2.toNat).sum = a.toNat := by
  rw [products a xs gates, one, Nat.mul_one]

-- All three colors are expressed in the outgoing direction. The tuple
-- indexed by i,j has third color -i-j (mod 3). Its tag also represents
-- the product for the two other pairs by mutual implication.
theorem vertex (a1 a2 b1 b2 c1 c2 : Int)
    (t01 t02 t10 t11 t12 t20 t21 t22 : Int)
    (ha1 : (a1-t10-t11-t12)%3 = 0)
    (ha2 : (a2-t20-t21-t22)%3 = 0)
    (hb1 : (b1-t01-t11-t21)%3 = 0)
    (hb2 : (b2-t02-t12-t22)%3 = 0)
    (hc1 : (c1-t02-t11-t20)%3 = 0)
    (hc2 : (c2-t01-t10-t22)%3 = 0) :
    (a1+2*a2+b1+2*b2+c1+2*c2)%3 = 0 := by
  omega

theorem shift (x0 x1 x2 y1 y2 : Int)
    (total : (x0+x1+x2-1)%3 = 0)
    (m1 : (y1-x2)%3 = 0) (m2 : (y2-x0)%3 = 0) :
    (y1+2*y2-(x1+2*x2)+1)%3 = 0 := by
  omega

#print axioms tag
#print axioms products
#print axioms partition
#print axioms vertex
#print axioms shift

end PhysicalChargeProduct
