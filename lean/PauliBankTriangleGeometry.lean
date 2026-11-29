import TwoBankNativeCost

/-! Two homogeneous triangles certify the sharp quadratic lower bound at unequal biases. -/
namespace PauliBank

def denom : Int := 288230376151711744
def originNum : Int := 27065987806868645
def slopeNum : Int := 44814046060476615

def hit (s t : Int) : Linear := ⟨1+s,1+t,1⟩
def miss (s t : Int) : Linear := ⟨3-s,3-t,3⟩
def common : Linear := ⟨1,1,1⟩
def large : Linear := ⟨1,1,0⟩
def small : Linear := ⟨1,0,0⟩

def atSigns (s t : Int) : Triangle 30 :=
  costTriangle (hit s s) (miss s s) (hit t 0) (miss t 0)

def slack (t : Int) : Triangle 30 :=
  let mass28 := common.power (.base 1) 28
  let square := Triangle.add (large.apply (large.apply mass28)) (small.apply (small.apply mass28))
  Triangle.add (Triangle.add (atSigns 1 t) (atSigns (-1) (-t)))
    (Triangle.add (Triangle.scale (120*slopeNum) square)
      (Triangle.scale (-240*originNum) (common.power (.base 1) 30)))

theorem eval_atSigns (r s w : ℝ) (a b : Int) :
    Triangle.eval r s w (atSigns a b) =
      rawCost ((r+s+w)+a*(r+s)) (3*(r+s+w)-a*(r+s))
              ((r+s+w)+b*r) (3*(r+s+w)-b*r) := by
  rw [atSigns,eval_costTriangle]
  congr 1 <;> simp only [Linear.value,hit,miss,Int.cast_add,Int.cast_sub,Int.cast_one,
    Int.cast_zero,Int.cast_ofNat] <;> ring

theorem eval_slack (r s w : ℝ) (t : Int) :
    Triangle.eval r s w (slack t) =
      rawCost ((r+s+w)+(r+s)) (3*(r+s+w)-(r+s))
        ((r+s+w)+t*r) (3*(r+s+w)-t*r) +
      rawCost ((r+s+w)-(r+s)) (3*(r+s+w)+(r+s))
        ((r+s+w)-t*r) (3*(r+s+w)+t*r) +
      120*(slopeNum:ℝ)*((r+s)^2+r^2)*(r+s+w)^28 -
      240*(originNum:ℝ)*(r+s+w)^30 := by
  simp only [slack,Triangle.eval_add,Triangle.eval_scale,eval_atSigns,Linear.apply,
    Triangle.eval_linear,Linear.eval_power,Linear.value,common,large,small,Triangle.eval,
    Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_zero,Int.cast_one,Int.cast_ofNat,
    neg_one_mul,one_mul,zero_mul,mul_one,add_zero]
  simp only [←sub_eq_add_neg,neg_mul,sub_neg_eq_add]
  generalize (r+s+w)^28 = mass28
  generalize (r+s+w)^30 = mass30
  ring

end PauliBank
