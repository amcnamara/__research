import RobustNativePositivePartition

/-! Rational certificates for the square-root envelope at doubled native activity. -/
namespace RobustLift.Positive.Native

private theorem geometric_bound (v u n : Nat) (space : n*u≤v) :
    (v+u)^n*(v-n*u) ≤ v^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have fits : n*u≤v := by rw [Nat.succ_mul] at space; omega
    let k := v-(n+1)*u
    have old : v-n*u=k+u := by dsimp [k]; rw [Nat.succ_mul] at *; omega
    have kk : k≤v := Nat.sub_le _ _
    have step : (v+u)*k≤v*(v-n*u) := by
      rw [old,Nat.add_mul,Nat.mul_add]
      exact Nat.add_le_add_left (by simpa only [Nat.mul_comm u] using Nat.mul_le_mul_right u kk) _
    calc
      _ = (v+u)^n*((v+u)*k) := by
        change (v+u)^(n+1)*k=_
        rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ (v+u)^n*(v*(v-n*u)) := Nat.mul_le_mul_left _ step
      _ = ((v+u)^n*(v-n*u))*v := by ac_rfl
      _ ≤ v^(n+1)*v := Nat.mul_le_mul_right _ (ih fits)
      _ = _ := (Nat.pow_succ ..).symm

private theorem group_bound (m u l : Nat) (lp : 0<l) (cap : u≤m) :
    (m-u)*(m*l+u)^l≤m*(m*l)^l := by
  have fits : l*u≤m*l := by simpa only [Nat.mul_comm l] using Nat.mul_le_mul_right l cap
  have h := geometric_bound (m*l) u l fits
  rw [Nat.mul_comm l u,←Nat.mul_sub_right_distrib,Nat.pow_succ] at h
  apply Nat.le_of_mul_le_mul_right (c := l) _ lp
  calc
    _ = (m*l+u)^l*((m-u)*l) := by ac_rfl
    _ ≤ (m*l)^l*(m*l) := h
    _ = _ := by ac_rfl

theorem grouped_root_bound (m u l g k : Nat) (lp : 0<l) (cap : u<m)
    (certificate : m^g≤k*(m-u)^g) :
    (m*l+u)^(l*g) ≤ k*(m*l)^(l*g) := by
  have each := Nat.pow_le_pow_left (group_bound m u l lp (Nat.le_of_lt cap)) g
  simp only [Nat.mul_pow,←Nat.pow_mul] at each
  apply Nat.le_of_mul_le_mul_left (c := (m-u)^g) _ (Nat.pow_pos (by omega))
  calc
    _ ≤ m^g*(m*l)^(l*g) := by simpa only [Nat.mul_pow] using each
    _ ≤ (k*(m-u)^g)*(m*l)^(l*g) := Nat.mul_le_mul_right _ certificate
    _ = _ := by ac_rfl

/-- The doubled microscopic activity has the rational upper square root 17/(25 * 2^125). -/
theorem doubled_root (d : FiveRow.Printer) :
    (2*bad (activityTable d))*(25*2^125)^2≤good (activityTable d)*17^2 := by
  cases d <;> decide

theorem root_envelope : (25*2^125+17)^(2^125) ≤ 2*(25*2^125)^(2^125) := by
  have h := grouped_root_bound 800 17 (2^120) 32 2 (by decide) (by decide) (by decide)
  simpa only [show 800*2^120=25*2^125 by decide,show 2^120*32=2^125 by decide] using h

/-- At the next binary precision even the first-order term exceeds the factor-two budget. -/
theorem next_root_too_small (d : FiveRow.Printer) :
    good (activityTable d) < (2*bad (activityTable d))*(2^126)^2 := by
  cases d <;> decide

private theorem first_order (v u n : Nat) :
    v^n*(v+n*u)≤v*(v+u)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ ≤ v^(n+1)*(v+(n+1)*u)+v^n*(n*u*u) := Nat.le_add_right _ _
      _ = (v^n*(v+n*u))*(v+u) := by
        simp only [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul]; ac_rfl
      _ ≤ (v*(v+u)^n)*(v+u) := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- Every rational square-root majorant at the doubled activity exceeds the next dyadic budget. -/
theorem next_envelope_fails (d : FiveRow.Printer) (u v : Nat) (vp : 0<v)
    (root : (2*bad (activityTable d))*v^2≤good (activityTable d)*u^2) :
    2*v^(2^126)<(v+u)^(2^126) := by
  let n := 2^126
  let a := 2*bad (activityTable d)
  let b := good (activityTable d)
  have strict : b<a*n^2 := next_root_too_small d
  have cap : a*v^2≤b*u^2 := root
  have ap : 0<a := by
    apply Nat.pos_of_ne_zero; intro eq
    rw [eq,Nat.zero_mul] at strict
    exact Nat.not_lt_zero _ strict
  have up : 0<u := by
    cases h : u with
    | zero =>
      rw [h] at cap
      have := Nat.mul_pos ap (Nat.pow_pos (n := 2) vp)
      simp at cap; omega
    | succ j => omega
  have grown : v<n*u := by
    apply Nat.lt_of_not_ge; intro le
    have lo := Nat.mul_le_mul_left a (Nat.pow_le_pow_left le 2)
    rw [Nat.mul_pow] at lo
    have hi := Nat.mul_lt_mul_of_pos_right strict (Nat.pow_pos (n := 2) up)
    rw [Nat.mul_assoc] at hi
    omega
  apply Nat.lt_of_not_ge; intro contrary
  apply Nat.not_lt_of_ge (Nat.mul_le_mul_left v contrary)
  have twice (a b : Nat) : a*(2*b)=b*(a+a) := by rw [Nat.two_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm a b]
  calc
    _ = v^n*(v+v) := twice _ _
    _ < v^n*(v+n*u) := Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos vp)
    _ ≤ v*(v+u)^n := first_order v u n

end RobustLift.Positive.Native
