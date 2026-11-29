import PauliSocketEqualPairs

/-! Homogenize the two signed, rounded tilt banks on the two real triangles. -/
namespace PauliSocket
open PauliBank

def rawInt (a b c d : Int) : Int :=
  ∑ i : Bin, (Nat.choose 15 i.val*a^i.val*b^(15-i.val)) *
    ∑ j : Bin, (Nat.choose 15 j.val*c^j.val*d^(15-j.val))*(weight i j:Int)

noncomputable def raw (a b c d : ℝ) : ℝ :=
  ∑ i : Bin, countWeight a b i * ∑ j : Bin, countWeight c d j*(weight i j:ℝ)

theorem cast_rawInt (a b c d : Int) :
    (rawInt a b c d : ℝ)=raw a b c d := by simp [rawInt,raw,countWeight]

def rawTriangle (a b c d : Linear) : Triangle 30 :=
  triangleSum fun i : Bin => weightedTerm a b i (triangleSum fun j : Bin =>
    Triangle.scale (weight i j:Int) (weightedTerm c d j (.base 1)))

theorem eval_rawTriangle (r s w : ℝ) (a b c d : Linear) :
    Triangle.eval r s w (rawTriangle a b c d) =
      raw (a.value r s w) (b.value r s w) (c.value r s w) (d.value r s w) := by
  simp only [rawTriangle,eval_triangleSum,eval_weightedTerm,Triangle.eval_scale,Triangle.eval,
    Int.cast_one,mul_one,Int.cast_natCast,raw]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem rawTriangle_pos (a b c d : Linear) (ha : a.isPositive) (hb : b.isPositive)
    (hc : c.isPositive) (hd : d.isPositive) : (rawTriangle a b c d).positive=true := by
  apply sum_pos
  intro i
  apply weighted_pos _ _ ha hb
  apply sum_pos
  intro j
  exact Triangle.scale_pos _ (by exact_mod_cast Nat.zero_le (weight i j)) _
    (weighted_pos _ _ hc hd _ _ rfl)

def orient (a b : Int) := rawTriangle (hit a a) (hit (-a) (-a)) (hit b 0) (hit (-b) 0)
theorem orient_pos (a b : Int) (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) :
    (orient a b).positive=true := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> apply rawTriangle_pos <;> decide +revert

theorem eval_orient (r s w : ℝ) (a b : Int) :
    Triangle.eval r s w (orient a b) = raw ((r+s+w)+a*(r+s)) ((r+s+w)-a*(r+s))
      ((r+s+w)+b*r) ((r+s+w)-b*r) := by
  rw [orient,eval_rawTriangle]
  congr 1 <;> simp only [Linear.value,hit,Int.cast_add,Int.cast_neg,Int.cast_one,Int.cast_zero] <;> ring

def lowerPoly (t : Int) : Triangle 30 :=
  Triangle.scale (10^9) (Triangle.add (orient 1 t) (orient (-1) (-t)))

def upperPoly : Triangle 30 :=
  let m := common.power (.base 1) 28
  let sq := Triangle.add (large.apply (large.apply m)) (small.apply (small.apply m))
  Triangle.add (Triangle.scale (2*(originNum:Int)*10^9) (common.power (.base 1) 30))
               (Triangle.scale (2^120*23234901) sq)

theorem lower_pos (t : Int) (ht : t=1 ∨ t= -1) : (lowerPoly t).positive=true :=
  Triangle.scale_pos _ (by decide) _ (Triangle.add_pos _ _ (orient_pos 1 t (Or.inl rfl) ht)
    (orient_pos (-1) (-t) (Or.inr rfl) (by rcases ht with rfl|rfl <;> decide)))

set_option maxRecDepth 8192 in
theorem upper_pos : upperPoly.positive=true := by
  have ap (l : Linear) (h : l.isPositive) {d : Nat} (p : Triangle d) (hp : p.positive=true) :
      (l.apply p).positive=true := l.power_pos h p hp 1
  have h := common.power_pos (by decide +revert) (.base 1) (by rfl) 28
  have big := ap large (by decide +revert) _ (ap large (by decide +revert) _ h)
  have little := ap small (by decide +revert) _ (ap small (by decide +revert) _ h)
  unfold upperPoly
  apply Triangle.add_pos
  · exact Triangle.scale_pos (2*(originNum:Int)*10^9) (by decide) _
      (common.power_pos (by decide +revert) _ rfl 30)
  · have hs : (0:Int) ≤ 2^120*23234901 := by positivity
    exact Triangle.scale_pos _ hs _ (Triangle.add_pos _ _ big little)

theorem eval_lower (r s w : ℝ) (t : Int) :
    Triangle.eval r s w (lowerPoly t) = 10^9*(
      raw ((r+s+w)+(r+s)) ((r+s+w)-(r+s)) ((r+s+w)+t*r) ((r+s+w)-t*r) +
      raw ((r+s+w)-(r+s)) ((r+s+w)+(r+s)) ((r+s+w)-t*r) ((r+s+w)+t*r)) := by
  simp only [lowerPoly,Triangle.eval_add,Triangle.eval_scale,eval_orient,Int.cast_pow,Int.cast_ofNat,
    Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,neg_mul,sub_neg_eq_add,←sub_eq_add_neg]

theorem eval_upper (r s w : ℝ) :
    Triangle.eval r s w upperPoly = 2*(originNum:ℝ)*10^9*(r+s+w)^30 +
      2^120*23234901*((r+s)^2+r^2)*(r+s+w)^28 := by
  simp only [upperPoly,Triangle.eval_add,Triangle.eval_scale,Linear.apply,Triangle.eval_linear,
    Linear.eval_power,Linear.value,common,large,small,Triangle.eval,Int.cast_one,Int.cast_zero,
    Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,one_mul,zero_mul,add_zero,mul_one]
  generalize (r+s+w)^30 = m30
  generalize (r+s+w)^28 = m28
  ring

end PauliSocket
