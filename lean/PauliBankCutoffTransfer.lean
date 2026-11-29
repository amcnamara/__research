import PauliBankTriangleGeometry

/-! Globalizing the two signed triangles and applying a separately supplied squared-bias budget. -/
namespace PauliBank

noncomputable def origin : ℝ := (originNum:ℝ)/(denom:ℝ)
noncomputable def slope : ℝ := (slopeNum:ℝ)/(denom:ℝ)

theorem countWeight_total (p : ℝ) :
    ∑ i : Bin, countWeight p (1-p) i = 1 := by
  unfold countWeight
  rw [Fin.sum_univ_eq_sum_range (fun k => (Nat.choose 15 k : ℝ)*p^k*(1-p)^(15-k))]
  calc
    _ = (p+(1-p))^15 := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = 1 := by ring

theorem countWeight_nonneg {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Bin) :
    0 ≤ countWeight p (1-p) i := by
  unfold countWeight
  have h : 0 ≤ 1-p := sub_nonneg.mpr hp'
  positivity

def natPrice (a b c d : Nat) : Nat :=
  ∑ i : Bin, (Nat.choose 15 i.val*a^i.val*b^(15-i.val)) *
    ∑ j : Bin, (Nat.choose 15 j.val*c^j.val*d^(15-j.val))*min i.val j.val

theorem cast_natPrice (a b c d : Nat) :
    (natPrice a b c d : ℝ) = rawCost a b c d := by
  simp [natPrice,rawCost,countWeight]

theorem origin_agrees : sharedCost 0 0 = origin := by
  have mass : natPrice 1 3 1 3 = 3247918536824237400 := by decide
  have castMass := cast_natPrice 1 3 1 3
  rw [mass] at castMass
  norm_num at castMass
  norm_num [sharedCost,bankCost,origin,originNum,denom,←castMass]

def coneBound (t : Int) : Prop :=
  ∀ r s w : ℝ, 0≤r → 0≤s → 0≤w → 0 ≤ Triangle.eval r s w (slack t)

private theorem triangle_bound {r s w : ℝ} (hr : 0≤r) (hs : 0≤s) (hw : 0≤w)
    (total : r+s+w=1) (sign : Int) (h : coneBound sign)
    (signCases : sign=1 ∨ sign= -1) :
    origin-slope*((r+s)^2+r^2)/2 ≤ sharedCost (r+s) (sign*r) := by
  have val := h r s w hr hs hw
  rw [eval_slack,total] at val
  rcases signCases with rfl|rfl <;>
    simp only [sharedCost,bankCost,origin,slope,denom,slopeNum,originNum,
      Int.cast_ofNat,Int.cast_neg,Int.cast_one,one_mul,neg_one_mul,one_pow,mul_one,
      neg_neg,←sub_eq_add_neg,sub_neg_eq_add,neg_mul] at val ⊢ <;> linarith

/-- The two finite complete coefficient checks imply the inequality at every real point. -/
theorem full_square_of_triangles
    (same : coneBound 1)
    (opp : coneBound (-1))
    (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    origin-slope*(x^2+y^2)/2 ≤ sharedCost x y := by
  have positiveSide (a b : ℝ) (ha : 0≤a) (h1 : a≤1) (hb : |b|≤a) :
      origin-slope*(a^2+b^2)/2 ≤ sharedCost a b := by
    by_cases h : 0≤b
    · have h' := triangle_bound h (sub_nonneg.mpr (by simpa [abs_of_nonneg h] using hb))
        (sub_nonneg.mpr h1) (r:=b) (s:=a-b) (w:=1-a) (by ring) 1 same (Or.inl rfl)
      simpa only [add_sub_cancel,Int.cast_one,one_mul] using h'
    · have neg : 0≤ -b := by linarith
      have lim : -b≤a := by simpa [abs_of_neg (lt_of_not_ge h)] using hb
      have h' := triangle_bound neg (sub_nonneg.mpr lim) (sub_nonneg.mpr h1)
        (r:= -b) (s:=a- (-b)) (w:=1-a) (by ring) (-1) opp (Or.inr rfl)
      simpa only [add_sub_cancel,Int.cast_neg,Int.cast_one,neg_one_mul,neg_neg,neg_sq] using h'
  have ordered (a b : ℝ) (ha : |a|≤1) (hb : |b|≤|a|) :
      origin-slope*(a^2+b^2)/2 ≤ sharedCost a b := by
    by_cases h : 0≤a
    · rw [abs_of_nonneg h] at ha hb
      exact positiveSide a b h ha hb
    · have eq := abs_of_neg (lt_of_not_ge h)
      rw [eq] at ha hb
      have h' := positiveSide (-a) (-b) (by linarith) ha (by simpa using hb)
      simpa only [neg_sq,shared_flip] using h'
  rcases le_total |y| |x| with h|h
  · exact ordered x y hx h
  · have h' := ordered y x hy h
    simpa only [shared_swap y x,add_comm (y^2) (x^2)] using h'

theorem weighted_transfer {n : Nat} (weight x y : Fin n → ℝ)
    (hw : ∀ i, 0≤weight i) (mass : ∑ i, weight i = 1)
    (cost : ∀ i, origin-slope*(x i^2+y i^2)/2 ≤ sharedCost (x i) (y i))
    (quartic : ∑ i, weight i*((x i^2+y i^2)/2) ≤ 4/(2:ℝ)^12)
    (nativeLoss : ℝ)
    (folded : (∑ i, weight i*sharedCost (x i) (y i)) - 1/(2:ℝ)^54 ≤ nativeLoss) :
    (3:ℝ)/32 + 2/10^6 < nativeLoss := by
  have combine := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (cost i) (hw i))
  have algebra :
      (∑ i, weight i*(origin-slope*(x i^2+y i^2)/2)) =
      origin - slope*(∑ i, weight i*((x i^2+y i^2)/2)) := by
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    rw [←Finset.sum_mul,mass,one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [algebra] at combine
  have positiveSlope : 0 ≤ slope := by norm_num [slope,slopeNum,denom]
  have m := mul_le_mul_of_nonneg_left quartic positiveSlope
  have numeric : (3:ℝ)/32 + 2/10^6 < origin - slope*(4/(2:ℝ)^12) - 1/(2:ℝ)^54 := by
    norm_num [origin,slope,originNum,slopeNum,denom]
  linarith

end PauliBank
