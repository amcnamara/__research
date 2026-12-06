import Std.Tactic

/-! Local fields high on both inserted path sites and low on both five-site
ornaments. Endpoint fields are accounted for elsewhere in the conditional law. -/
namespace OriginalVerticesInUniformPlanarFrames

def bit (b : Bool) : Int := if b then 1 else 0
def site (x : Fin 32) (i : Nat) : Int := bit (x.val.testBit i)

def ornament (x : Fin 32) (parent : Bool) : Int :=
  let p := site x 0
  let a := site x 1
  let b := site x 2
  let c := site x 3
  let d := site x 4
  2 * (bit parent*p + p*a + p*b + a*c + a*d + b*c + b*d + c*d) - (p+a+b+c+d)

theorem low_ornament : ∀ (x : Fin 32) (p : Bool), -2 ≤ ornament x p := by decide

theorem six_attains : ∀ p : Bool, ornament 6 p = -2 := by decide

def path (u v a b : Bool) : Int :=
  -5*(bit a+bit b)+2*(bit a*bit b + bit u*bit a + bit v*bit b)

theorem path_floor : ∀ u v a b : Bool, -8+2*bit u+2*bit v ≤ path u v a b := by decide

theorem four_free_endpoint_prices (u v a b : Bool) (x y : Fin 32) :
    -12+2*bit u+2*bit v ≤ path u v a b + ornament x a + ornament y b := by
  have h := path_floor u v a b
  have hx := low_ornament x a
  have hy := low_ornament y b
  omega

theorem physical_interiors_attain : ∀ u v : Bool,
    path u v true true + ornament 6 true + ornament 6 true = -12+2*bit u+2*bit v := by decide

#print axioms four_free_endpoint_prices
#print axioms physical_interiors_attain
end OriginalVerticesInUniformPlanarFrames
