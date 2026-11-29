import Std.Tactic

namespace PairedSignedStarPhase

def sign (b : Bool) : Int := if b then -1 else 1

def agrees (c : Bool × Bool) : Bool := c.1 == c.2

/-- Sum the signs of every subset of the actual target/read bit pairs.
The incoming sign includes the already selected named rows. -/
def maskedSum : List (Bool × Bool) → Bool → Int
  | [], b => sign b
  | c::cs, b => maskedSum cs b + maskedSum cs (xor b (xor c.1 c.2))

theorem signedFilter (cs : List (Bool × Bool)) (b : Bool) :
    maskedSum cs b =
    if cs.all agrees then sign b * (2:Int)^cs.length else 0 := by
  induction cs generalizing b with
  | nil => simp [maskedSum]
  | cons c cs ih =>
    obtain ⟨target,value⟩ := c
    cases target <;> cases value <;> cases b <;> cases h : cs.all agrees <;>
      simp [maskedSum,agrees,ih,h,sign,Int.pow_succ] <;> omega

/-- A real amplitude pair has visibility numerator between the negative
and positive sum of the two intensities. Summing two such inequalities
gives the complex-amplitude version. -/
theorem visibility (a b : Int) :
    -(a*a+b*b) ≤ 2*(a*b) ∧ 2*(a*b) ≤ a*a+b*b := by
  have square (x : Int) : 0 ≤ x*x := by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have low := square (a+b)
  have high := square (a-b)
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.mul_comm b a] at low high
  omega

end PairedSignedStarPhase
