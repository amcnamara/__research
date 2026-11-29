import PauliSocketTiltLaw

/-! Removing the rounding at the origin by pairing the two simultaneous pivot signs. -/
namespace PauliSocket
open PauliBank

noncomputable def ratio (a : ℝ) (i : Bin) := (1+a)^i.val*(1-a)^(15-i.val)

theorem status_ratio (a : ℝ) (i : Bin) : status a i = status 0 i * ratio a i := by
  unfold status countWeight ratio
  simp only [add_zero,sub_zero,div_pow,one_pow]
  ring

private theorem reflected (a : ℝ) (i : Bin) :
    ratio a i*ratio (-a) i = (1-a^2)^15 := by
  calc
    _ = ((1+a)*(1-a))^i.val*((1+a)*(1-a))^(15-i.val) := by
      simp only [ratio,mul_pow,sub_neg_eq_add,←sub_eq_add_neg]
      ring
    _ = _ := by rw [←pow_add,show i.val+(15-i.val)=15 by omega]; ring

private theorem ratio_nonnegative {a : ℝ} (ha : |a|≤1) (i : Bin) : 0≤ratio a i := by
  obtain ⟨h1,h2⟩ := abs_le.mp ha
  have h : 0≤1+a := by linarith
  have k : 0≤1-a := by linarith
  unfold ratio
  positivity

private theorem bernoulli (v : ℝ) (hv : 0≤v) (n : Nat) :
    1-(n:ℝ)*(1-v) ≤ v^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have q := mul_le_mul_of_nonneg_right ih hv
    nlinarith only [q,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (1-v))]

private theorem reflected_average (p q h : ℝ) (hpq : 0≤p+q) (hh : 0≤h) (limit : h≤1)
    (prod : p*q=h) : 2*h≤p+q := by
  apply (sq_le_sq₀ (by positivity) hpq).mp
  nlinarith only [sq_nonneg (p-q),prod,mul_nonneg hh (sub_nonneg.mpr limit)]

private theorem atom_reflection (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) (i j : Bin) :
    1-15*(x^2+y^2) ≤ (ratio x i*ratio y j+ratio (-x) i*ratio (-y) j)/2 := by
  let p := ratio x i*ratio y j
  let q := ratio (-x) i*ratio (-y) j
  let v := (1-x^2)*(1-y^2)
  have hx2 : x^2≤1 := by simpa using (sq_le_sq₀ (abs_nonneg x) (by norm_num : (0:ℝ)≤1)).mpr hx
  have hy2 : y^2≤1 := by simpa using (sq_le_sq₀ (abs_nonneg y) (by norm_num : (0:ℝ)≤1)).mpr hy
  have hv : 0≤v := mul_nonneg (sub_nonneg.mpr hx2) (sub_nonneg.mpr hy2)
  have hv' : v≤1 := by
    have h := mul_le_mul_of_nonneg_right (sub_le_self 1 (sq_nonneg x)) (sub_nonneg.mpr hy2)
    dsimp [v]
    linarith [sq_nonneg y]
  have mass : p*q=v^15 := by
    dsimp [p,q,v]
    rw [mul_pow,←reflected x i,←reflected y j]
    ring
  have hp := mul_nonneg (ratio_nonnegative hx i) (ratio_nonnegative hy j)
  have hq := mul_nonneg (ratio_nonnegative (show |-x|≤1 by simpa) i)
    (ratio_nonnegative (show |-y|≤1 by simpa) j)
  have hpq : 0≤p+q := add_nonneg hp hq
  have a : 0≤v^15 := pow_nonneg hv _
  have b : v^15≤1 := pow_le_one₀ hv hv'
  calc
    _ ≤ 1-(15:ℝ)*(1-v) := by
      dsimp [v]
      nlinarith only [mul_nonneg (sq_nonneg x) (sq_nonneg y)]
    _ ≤ v^15 := bernoulli v hv 15
    _ ≤ (p+q)/2 := (le_div_iff₀ (by norm_num)).mpr <| by
      simpa only [mul_comm (v^15) 2] using reflected_average p q (v^15) hpq a b mass

private theorem shared_terms (f : Bin → Bin → ℝ) (x y : ℝ) :
    shared f x y = ∑ i : Bin, ∑ j : Bin,
      (status 0 i*status 0 j*f i j)*((ratio x i*ratio y j+ratio (-x) i*ratio (-y) j)/2) := by
  unfold shared bank
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [status_ratio x i,status_ratio y j,status_ratio (-x) i,status_ratio (-y) j]
  ring

theorem reflection_lower (f : Bin → Bin → ℝ) (hf : ∀ i j, 0≤f i j)
    (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    (1-15*(x^2+y^2))*bank f 0 0 ≤ shared f x y := by
  rw [shared_terms]
  simp only [bank,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  have h := mul_le_mul_of_nonneg_left (atom_reflection x y hx hy i j)
    (mul_nonneg (mul_nonneg (status_nonneg (by norm_num : |(0:ℝ)|≤1) i)
      (status_nonneg (by norm_num : |(0:ℝ)|≤1) j)) (hf i j))
  linarith only [h]

noncomputable def residual (i j : Bin) := capCell i j - trueCell i j

theorem residual_at_center : bank residual 0 0 ≤ 1/unit := by
  rw [←bank_const (1/(unit:ℝ)) 0 0]
  exact bank_mono (by norm_num) (by norm_num) (fun i j => (cell_error i j).2)

theorem residual_sub (x y : ℝ) : shared residual x y = shared capCell x y - tilt x y := by
  have sub (a b : ℝ) : bank residual a b=bank capCell a b-bank trueCell a b :=
    bank_sub capCell trueCell a b
  simp only [tilt,shared,sub]
  ring

#print axioms PauliSocket.reflection_lower
end PauliSocket
