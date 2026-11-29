import PauliBankTriangleCertificate

/-! Exact unequal and opposite bank controls, with all arithmetic reduced to integer row counts. -/
namespace PauliBank

private theorem weight_div (a b d : ℝ) (i : Bin) :
    countWeight (a/d) (b/d) i = countWeight a b i / d^15 := by
  have power : d^i.val*d^(15-i.val) = d^15 := by
    rw [←pow_add,show i.val+(15-i.val)=15 by omega]
  unfold countWeight
  simp only [div_pow]
  rw [←power]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

private theorem raw_div (a b c e d : ℝ) :
    rawCost (a/d) (b/d) (c/d) (e/d) = rawCost a b c e / d^30 := by
  unfold rawCost
  simp_rw [weight_div,div_mul_eq_mul_div,←Finset.sum_div]
  simp only [←mul_div_assoc,div_mul_eq_mul_div,div_div,←Finset.sum_div]
  ring

def signedNumerator (m x y : Int) :=
  integerRaw (m+x) (3*m-x) (m+y) (3*m-y) +
  integerRaw (m-x) (3*m+x) (m-y) (3*m+y)

/-- A direct evaluation at any signed rational pair with the same nonzero denominator. -/
theorem shared_at_ratio (m x y : Int) (hm : (m:ℝ)≠0) :
    sharedCost ((x:ℝ)/m) ((y:ℝ)/m) =
      (signedNumerator m x y:ℝ) / (60*(4*(m:ℝ))^30) := by
  have reduce (a b : ℝ) : bankCost (a/m) (b/m) =
      rawCost (m+a) (3*m-a) (m+b) (3*m-b)/(30*(4*(m:ℝ))^30) := by
    unfold bankCost
    rw [show 1+a/(m:ℝ)=((m:ℝ)+a)/m by field_simp,
        show 3-a/(m:ℝ)=(3*(m:ℝ)-a)/m by field_simp,
        show 1+b/(m:ℝ)=((m:ℝ)+b)/m by field_simp,
        show 3-b/(m:ℝ)=(3*(m:ℝ)-b)/m by field_simp, raw_div]
    ring
  simp only [sharedCost,←neg_div, reduce,signedNumerator,Int.cast_add,Int.cast_sub,Int.cast_mul,
    Int.cast_ofNat,cast_integerRaw,←sub_eq_add_neg,sub_neg_eq_add]
  ring

theorem opposite_endpoints :
    sharedCost 1 (-1) = 0 ∧
    (sharedCost 1 (-1) + sharedCost 1 1)/2 = (57414019:ℝ)/1073741824 := by
  have a : signedNumerator 1 1 (-1) = 0 := by decide
  have b : signedNumerator 1 1 1 = 7397740018107678720 := by decide
  have ha := shared_at_ratio 1 1 (-1) (by norm_num)
  have hb := shared_at_ratio 1 1 1 (by norm_num)
  norm_num [a] at ha
  norm_num [b] at hb
  constructor
  · exact ha
  · rw [ha,hb]
    norm_num

theorem unequal_signs :
    sharedCost (1/3) (-2/5) = (12018429980587122241620087949:ℝ)/160489808068608000000000000000 ∧
    sharedCost (1/3) (2/5) = (30410897025399704874320694427:ℝ)/320979616137216000000000000000 := by
  have ha := shared_at_ratio 15 5 (-6) (by norm_num)
  have hb := shared_at_ratio 15 5 6 (by norm_num)
  have a : signedNumerator 15 5 (-6) = 993319684286148993269595866757245239680000000000000000 := by decide
  have b : signedNumerator 15 5 6 = 1256725823627626568838934077624310912320000000000000000 := by decide
  norm_num [a] at ha
  norm_num [b] at hb
  exact ⟨by simpa only [neg_div] using ha,hb⟩

#print axioms PauliBank.unequal_signs
end PauliBank
