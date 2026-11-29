import PauliSocketTiltDigits
import PauliSocketTiltLaw

/-! Decode the integer comparison on the two triangles into an upper bound at all real biases. -/
namespace PauliSocket
open PauliBank

noncomputable def roundedSlope : ℝ := 23234901/10^9

private theorem status_scaled (a : ℝ) (i : Bin) :
    status a i = countWeight (1+a) (1-a) i/(2:ℝ)^15 := by
  have power : (2:ℝ)^i.val*2^(15-i.val) = 2^15 := by
    rw [←pow_add,show i.val+(15-i.val)=15 by omega]
  unfold status countWeight
  simp only [div_pow]
  rw [←power]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem bank_cap_raw (x y : ℝ) :
    bank capCell x y = raw (1+x) (1-x) (1+y) (1-y)/(2:ℝ)^120 := by
  simp only [bank,capCell,status_scaled,div_mul_div_comm,←Finset.sum_div,raw,unit]
  norm_num

theorem cap_center : bank capCell 0 0 = originCap := by
  have val := cast_rawInt 1 1 1 1
  rw [origin_count] at val
  simpa [bank_cap_raw,originCap,val.symm] using congrArg (fun v : ℝ => v/2^120) val.symm

private theorem triangle_bound {r s w : ℝ} (hr : 0≤r) (hs : 0≤s) (hw : 0≤w)
    (total : r+s+w=1) (t : Int) (ht : t=1 ∨ t= -1) :
    shared capCell (r+s) (t*r) ≤ originCap+roundedSlope*((r+s)^2+r^2)/2 := by
  have h := cone t ht r s w hr hs hw
  rw [eval_lower,eval_upper,total] at h
  rcases ht with rfl|rfl <;>
    simp only [shared,bank_cap_raw,originCap,roundedSlope,Int.cast_ofNat,Int.cast_neg,Int.cast_one,
      one_mul,neg_one_mul,one_pow,mul_one,neg_neg,←sub_eq_add_neg,sub_neg_eq_add,neg_mul] at h ⊢ <;>
    linarith only [h]

theorem rounded_envelope (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    shared capCell x y ≤ originCap+roundedSlope*(x^2+y^2)/2 := by
  have positiveSide (a b : ℝ) (ha : 0≤a) (h1 : a≤1) (hb : |b|≤a) :
      shared capCell a b ≤ originCap+roundedSlope*(a^2+b^2)/2 := by
    by_cases h : 0≤b
    · have h' := triangle_bound h (sub_nonneg.mpr (by simpa [abs_of_nonneg h] using hb))
        (sub_nonneg.mpr h1) (r:=b) (s:=a-b) (w:=1-a) (by ring) 1 (Or.inl rfl)
      simpa only [add_sub_cancel,Int.cast_one,one_mul] using h'
    · have neg : 0≤ -b := by linarith
      have lim : -b≤a := by simpa [abs_of_neg (lt_of_not_ge h)] using hb
      have h' := triangle_bound neg (sub_nonneg.mpr lim) (sub_nonneg.mpr h1)
        (r:= -b) (s:=a- (-b)) (w:=1-a) (by ring) (-1) (Or.inr rfl)
      simpa only [add_sub_cancel,Int.cast_neg,Int.cast_one,neg_one_mul,neg_neg,neg_sq] using h'
  have ordered (a b : ℝ) (ha : |a|≤1) (hb : |b|≤|a|) :
      shared capCell a b ≤ originCap+roundedSlope*(a^2+b^2)/2 := by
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
    simpa only [shared_cap_swap y x,add_comm (y^2) (x^2)] using h'

#print axioms PauliSocket.rounded_envelope
end PauliSocket
