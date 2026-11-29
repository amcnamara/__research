import PauliBankPositiveMass

namespace PauliBank

def integerRaw (a b c d : Int) : Int :=
  ∑ i : Bin, (Nat.choose 15 i.val*a^i.val*b^(15-i.val)) *
    ∑ j : Bin, (Nat.choose 15 j.val*c^j.val*d^(15-j.val))*(min i.val j.val : Nat)

theorem cast_integerRaw (a b c d : Int) :
    (integerRaw a b c d : ℝ) = rawCost a b c d := by
  simp [integerRaw,rawCost,countWeight]

def leftNumber (x y z : Int) : Int := 240*originNum*(x+y+z)^30

def rightNumber (t x y z : Int) : Int :=
  let m := x+y+z
  let s := x+y
  integerRaw (m+s) (3*m-s) (m+t*x) (3*m-t*x) +
  integerRaw (m-s) (3*m+s) (m-t*x) (3*m+t*x) +
  120*slopeNum*(s^2+x^2)*m^28

theorem slack_difference (t : Int) (x y z : ℝ) :
    Triangle.eval x y z (slack t) =
    Triangle.eval x y z (rightMass t) - Triangle.eval x y z leftMass := by
  simp only [slack,rightMass,leftMass,Triangle.eval_add,Triangle.eval_scale,Int.cast_mul,
    Int.cast_neg,Int.cast_ofNat]
  ring

theorem left_value (x y z : Int) :
    Triangle.eval x y z leftMass = (leftNumber x y z : ℝ) := by
  simp [leftMass,leftNumber,Linear.eval_power,Linear.value,common,Triangle.eval]

theorem right_value (t x y z : Int) :
    Triangle.eval x y z (rightMass t) = (rightNumber t x y z : ℝ) := by
  have h := eval_slack (x:ℝ) (y:ℝ) (z:ℝ) t
  rw [slack_difference,left_value] at h
  simp only [leftNumber,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at h
  simp only [rightNumber,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat,
    cast_integerRaw]
  exact sub_left_inj.mp h

theorem pack_left (b s : Nat) :
    Triangle.pack b s leftMass = (leftNumber (b^s:Nat) b 1).toNat := by
  have a := Triangle.eval_pack b s leftMass left_pos
  have e := left_value (b^s:Nat) b 1
  push_cast at e
  have t : (Triangle.pack b s leftMass : Int) = leftNumber (b^s:Nat) b 1 := by
    exact_mod_cast a.symm.trans e
  omega

theorem pack_right (t : Int) (ht : t=1 ∨ t= -1) (b s : Nat) :
    Triangle.pack b s (rightMass t) = (rightNumber t (b^s:Nat) b 1).toNat := by
  have a := Triangle.eval_pack b s (rightMass t) (right_pos t ht)
  have e := right_value t (b^s:Nat) b 1
  push_cast at e
  have result : (Triangle.pack b s (rightMass t) : Int) = rightNumber t (b^s:Nat) b 1 := by
    exact_mod_cast a.symm.trans e
  omega

/-- Every coefficient on either nonnegative side is smaller than this radix. -/
def radix : Nat := 2^128

theorem left_small : Triangle.mass leftMass < radix := by
  have h := pack_left 1 31
  simp only [Triangle.pack_one,one_pow,Nat.cast_one] at h
  rw [h]
  decide

theorem right_small (t : Int) (ht : t=1 ∨ t= -1) : Triangle.mass (rightMass t) < radix := by
  have h := pack_right t ht 1 31
  simp only [Triangle.pack_one,one_pow,Nat.cast_one] at h
  rw [h]
  rcases ht with rfl|rfl <;> decide

def numericalTest (t : Int) : Bool :=
  Triangle.digitCheck radix 31 30
    (leftNumber (radix^31:Nat) radix 1).toNat
    (rightNumber t (radix^31:Nat) radix 1).toNat

theorem cone_of_numerical (t : Int) (ht : t=1 ∨ t= -1) (test : numericalTest t = true) :
    coneBound t := by
  intro x y z hx hy hz
  have checked : Triangle.digitCheck radix 31 30 (Triangle.pack radix 31 leftMass)
      (Triangle.pack radix 31 (rightMass t)) = true := by
    rw [pack_left,pack_right t ht]
    exact test
  have h := Triangle.compare_digits (by decide : 30+1 ≤ 31) leftMass (rightMass t)
    left_pos (right_pos t ht) left_small (right_small t ht) checked hx hy hz
  rw [slack_difference]
  linarith only [h]

end PauliBank
