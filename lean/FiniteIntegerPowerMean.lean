import RobustWire

/-! The finite power-mean inequality in homogeneous natural-number arithmetic. -/
namespace RobustLift.Dyadic
open RobustLift

private theorem square (a b : Nat) : 2*(a*b)≤a*a+b*b := by
  rcases Nat.le_total a b with le|le
  · obtain ⟨t,rfl⟩ : ∃ t,b=a+t := ⟨b-a,by omega⟩
    simp only [Nat.two_mul,Nat.mul_add,Nat.add_mul,Nat.mul_comm t a]; omega
  · obtain ⟨t,rfl⟩ : ∃ t,a=b+t := ⟨a-b,by omega⟩
    simp only [Nat.two_mul,Nat.mul_add,Nat.add_mul,Nat.mul_comm t b]; omega

theorem integer_young (j a b : Nat) : (j+1)*a^j*b≤j*a^(j+1)+b^(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have high := Nat.mul_le_mul_right b ih
    have sq := Nat.mul_le_mul_left ((j+1)*a^j) (square a b)
    simp only [Nat.pow_succ,Nat.succ_eq_add_one,Nat.add_mul,Nat.mul_add,Nat.one_mul,
      Nat.two_mul] at sq high ⊢
    simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] at sq high ⊢
    omega

theorem power_mean (xs : List α) (w f : α → Nat) (j : Nat) :
    (total (fun x => w x*f x) xs)^(j+1) ≤ (total w xs)^j*total (fun x => w x*(f x)^(j+1)) xs := by
  let z := total w xs
  let m := total (fun x => w x*f x) xs
  let s := total (fun x => w x*(f x)^(j+1)) xs
  by_cases pos : 0<z
  · have localBound (x : α) : w x*((j+1)*m^j*(z*f x))≤w x*(j*m^(j+1)+(z*f x)^(j+1)) :=
      Nat.mul_le_mul_left _ (integer_young j m (z*f x))
    have bound : ((j+1)*m^j*z)*m ≤ (j*m^(j+1))*z+z^(j+1)*s := by
      calc
        _ = total (fun x => w x*((j+1)*m^j*(z*f x))) xs := by
          change _*total (fun x => w x*f x) xs=_
          rw [←total_mul]; exact total_congr _ _ _ (by intro _ _; ac_rfl)
        _ ≤ total (fun x => w x*(j*m^(j+1)+(z*f x)^(j+1))) xs :=
          total_le _ _ _ (fun x _ => localBound x)
        _ = total (fun x => (j*m^(j+1))*w x+z^(j+1)*(w x*(f x)^(j+1))) xs := by
          apply total_congr; intro _ _
          rw [Nat.mul_add,Nat.mul_pow]; ac_rfl
        _ = _ := by rw [total_add,total_mul,total_mul]
    have eq : ((j+1)*m^j*z)*m=(j*m^(j+1))*z+z*m^(j+1) := by
      simp only [Nat.pow_succ,Nat.add_mul,Nat.one_mul]; ac_rfl
    rw [eq] at bound
    have cancel := Nat.le_of_add_le_add_left bound
    apply Nat.le_of_mul_le_mul_left (c := z) _ pos
    calc
      _ ≤ z^(j+1)*s := cancel
      _ = _ := by rw [Nat.pow_succ]; ac_rfl
  · have zero : m=0 := by
      apply total_zero; intro x hx
      have h := term_le xs w x hx
      change _≤z at h
      simp [show w x=0 by omega]
    change m^(j+1)≤_
    rw [zero,Nat.zero_pow (by omega : 0<j+1)]
    exact Nat.zero_le _

end RobustLift.Dyadic
