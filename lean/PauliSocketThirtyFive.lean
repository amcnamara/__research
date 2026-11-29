import PauliSocketTiltEnvelope
import PauliSocketCenterResidual

/-! The literal two-bank tilt and the all-clone-word exponent at thirty-five Pauli qubits. -/
namespace PauliSocket

theorem two_tilt_envelope (x y : ℝ) (hx : |x|≤1) (hy : |y|≤1) :
    tilt x y ≤ tilt 0 0 + slope*(x^2+y^2)/2 := by
  have s : 0≤x^2+y^2 := add_nonneg (sq_nonneg x) (sq_nonneg y)
  have hr := reflection_lower residual (fun i j => (cell_error i j).1) x y hx hy
  rw [residual_sub] at hr
  have h0 := residual_sub 0 0
  rw [bank_zero,bank_zero,cap_center] at h0
  have h := rounded_envelope x y hx hy
  have bounded := mul_le_mul_of_nonneg_left residual_at_center s
  have enough : roundedSlope+30/(unit:ℝ)≤slope := by norm_num [roundedSlope,slope,unit]
  have hs := mul_le_mul_of_nonneg_right enough s
  norm_num [unit,slope,roundedSlope] at h bounded hs ⊢
  linarith only [hr,h0,h,bounded,hs]

theorem origin_dominated : tilt 0 0 ≤ originCap := by
  simpa only [bank_zero,cap_center] using bounded_true 0 0 (by norm_num) (by norm_num)

theorem weighted_two_tilt {n : Nat} (w x y : Fin n → ℝ)
    (hw : ∀ i, 0≤w i) (mass : ∑ i, w i=1)
    (hx : ∀ i, |x i|≤1) (hy : ∀ i, |y i|≤1)
    (quartic : ∑ i, w i*((x i^2+y i^2)/2) ≤ 4/(2:ℝ)^35) :
    ∑ i, w i*tilt (x i) (y i) ≤ originCap+4*slope/2^35 := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (two_tilt_envelope _ _ (hx i) (hy i)) (hw i))
  have eq : (∑ i, w i*(tilt 0 0+slope*(x i^2+y i^2)/2)) =
      tilt 0 0 + slope*(∑ i, w i*((x i^2+y i^2)/2)) := by
    simp only [mul_add,Finset.sum_add_distrib,←Finset.sum_mul,mass,one_mul,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [eq] at h
  have hs := mul_le_mul_of_nonneg_left quartic (by norm_num [slope] : 0≤slope)
  linarith only [h,hs,origin_dominated]

/-- A is the actual pre-conditioning arithmetic mean of the star moments for a fixed clone
word. The quartic input and the total-variation estimate are supplied by the folded reduction. -/
theorem thirty_five_qubit_rate {n : Nat} (w x y : Fin n → ℝ)
    (hw : ∀ i, 0≤w i) (mass : ∑ i, w i=1)
    (hx : ∀ i, |x i|≤1) (hy : ∀ i, |y i|≤1)
    (quartic : ∑ i, w i*((x i^2+y i^2)/2) ≤ 4/(2:ℝ)^35)
    (A ξ : ℝ) (hA : 0<A) (hξ : ξ ≤ 1/2^44)
    (folded : A ≤ (∑ i, w i*tilt (x i) (y i))+u^30*ξ) :
    targetRate < rate A := by
  have h := weighted_two_tilt w x y hw mass hx hy quartic
  have noise := mul_le_mul_of_nonneg_left hξ (pow_nonneg u_pos.le 30)
  have a : A ≤ allowance (1/2^44) := by unfold allowance; linarith only [h,noise,folded]
  have g := Real.log_le_log hA a
  exact expanded_rate.trans_le (by unfold rate; linarith only [g])

/-- G counts base signed groups. The mode-conditioning and union bound cost is exactly the
factor supplied in 'bound'. The replication and two failure budgets use the original lift. -/
theorem after_conditioning (P G : Nat) (A bad : ℝ) (r : targetRate < rate A)
    (size : 4+(G:ℝ)*Real.log (1+60*(P:ℝ)) ≤ P*targetRate)
    (bound : bad ≤ (1+60*(P:ℝ))^G*Real.exp (-(P:ℝ)*rate A)) : bad < 1/16 := by
  have hp : 0≤(P:ℝ) := Nat.cast_nonneg _
  have h := mul_le_mul_of_nonneg_left r.le hp
  have s : 0<1+60*(P:ℝ) := by positivity
  have eq : (1+60*(P:ℝ))^G = Real.exp ((G:ℝ)*Real.log (1+60*(P:ℝ))) := by
    rw [Real.exp_nat_mul,Real.exp_log s]
  rw [eq,←Real.exp_add] at bound
  have small := Real.exp_le_exp.mpr (show (G:ℝ)*Real.log (1+60*(P:ℝ)) + -(P:ℝ)*rate A≤ -4 by linarith)
  have four : 16 < Real.exp 4 := by
    have one : 2<Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h4 := pow_lt_pow_left₀ one (by norm_num) (by decide : 4≠0)
    rw [←Real.exp_nat_mul] at h4
    norm_num at h4
    exact h4
  have last : Real.exp (-4) < 1/16 := by
    rw [Real.exp_neg]
    exact (by simpa only [one_div] using (inv_lt_inv₀ (Real.exp_pos 4) (by norm_num : (0:ℝ)<16)).mpr four)
  exact (bound.trans small).trans_lt last

#print axioms PauliSocket.two_tilt_envelope
#print axioms PauliSocket.thirty_five_qubit_rate
#print axioms PauliSocket.after_conditioning
end PauliSocket
