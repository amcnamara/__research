import RobustWire

/-! A rational upper bound on a dyadic partition ratio bounds its finite weighted mean. -/
namespace RobustLift.Dyadic
open RobustLift

/-- The supporting line through two consecutive integer values of the exponential. -/
theorem tangent (x h : Nat) : (x+1)*2^h ≤ 2^x+h*2^h := by
  by_cases small : x<h
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : x+1≤h)) (Nat.le_add_left _ _)
  · obtain ⟨j,rfl⟩ : ∃ j, x=h+j := ⟨x-h,by omega⟩
    have linear (i : Nat) : i+1≤2^i := by
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.pow_succ]; omega
    rw [Nat.pow_add]
    calc
      _ = (j+1)*2^h+h*2^h := by rw [←Nat.add_mul]; congr 1; omega
      _ ≤ 2^j*2^h+h*2^h := Nat.add_le_add_right (Nat.mul_le_mul_right _ (linear j)) _
      _ = _ := by ac_rfl

section
variable (xs : List α) (w e : α → Nat)

private def copies (f : Nat → Nat) : Nat → Nat → Nat
  | 0, t => f t
  | d+1, t => total (fun x => w x*copies f d (t+e x)) xs

private theorem monotone (f g : Nat → Nat) (le : ∀ t, f t≤g t) (d t : Nat) :
    copies xs w e f d t ≤ copies xs w e g d t := by
  induction d generalizing t with
  | zero => exact le t
  | succ d ih => exact total_le xs _ _ (fun x _ => Nat.mul_le_mul_left _ (ih (t+e x)))

private theorem additive (f g : Nat → Nat) (d t : Nat) :
    copies xs w e (fun h => f h+g h) d t=copies xs w e f d t+copies xs w e g d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih => simp only [copies,ih,Nat.mul_add,total_add]

private theorem scaled (a : Nat) (f : Nat → Nat) (d t : Nat) :
    copies xs w e (fun h => a*f h) d t=a*copies xs w e f d t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    simp only [copies,ih]
    rw [←total_mul]
    exact total_congr _ _ _ (by intro _ _; ac_rfl)

private theorem constant (a d t : Nat) : copies xs w e (fun _ => a) d t=a*(total w xs)^d := by
  induction d generalizing t with
  | zero => simp [copies]
  | succ d ih =>
    simp only [copies,ih,Nat.pow_succ]
    calc
      _=total (fun x => (a*(total w xs)^d)*w x) xs := total_congr _ _ _ (fun _ _ => Nat.mul_comm ..)
      _=_ := by rw [total_mul]; ac_rfl

private theorem exponential (d t : Nat) :
    copies xs w e (fun h => 2^h) d t=2^t*(total (fun x => w x*2^(e x)) xs)^d := by
  induction d generalizing t with
  | zero => simp [copies]
  | succ d ih =>
    simp only [copies,ih,Nat.pow_add,Nat.pow_succ]
    calc
      _=total (fun x => (2^t*(total (fun y => w y*2^(e y)) xs)^d)*(w x*2^(e x))) xs :=
        total_congr _ _ _ (by intro _ _; ac_rfl)
      _=_ := by rw [total_mul]; ac_rfl

private theorem first_moment (d t : Nat) :
    total w xs*copies xs w e (fun h => h) d t=
      (total w xs)^d*(t*total w xs+d*total (fun x => w x*e x) xs) := by
  let z := total w xs
  let s := total (fun x => w x*e x) xs
  change z*copies xs w e _ d t=z^d*(t*z+d*s)
  induction d generalizing t with
  | zero => simp [copies,Nat.mul_comm]
  | succ d ih =>
    simp only [copies,←total_mul]
    calc
      _=total (fun x => w x*(z^d*((t+e x)*z+d*s))) xs := by
        apply total_congr; intro x _
        rw [←ih]; ac_rfl
      _=total (fun x => (z^d*(t*z+d*s))*w x+(z^d*z)*(w x*e x)) xs := by
        apply total_congr; intro _ _
        simp only [Nat.add_mul,Nat.mul_add]; ac_rfl
      _=_ := by
        rw [total_add,total_mul,total_mul]
        change (z^d*(t*z+d*s))*z+(z^d*z)*s=z^(d+1)*(t*z+(d+1)*s)
        simp only [Nat.pow_succ,Nat.add_mul,Nat.mul_add,Nat.one_mul]; ac_rfl

/-- An integer power comparison at any rational threshold, including zero-weight atoms. -/
theorem mean_of_ratio (p d : Nat)
    (upper : (total (fun x => w x*2^(e x)) xs)^d ≤ 2^p*(total w xs)^d) :
    d*total (fun x => w x*e x) xs ≤ p*total w xs := by
  let z := total w xs
  let s := total (fun x => w x*e x) xs
  by_cases pos : 0<z
  · have bound := monotone xs w e (fun h => 2^p*h+2^p) (fun h => 2^h+p*2^p)
      (fun h => by simpa only [Nat.add_mul,Nat.one_mul,Nat.mul_comm h] using tangent h p) d 0
    rw [additive,scaled,constant,additive,exponential,constant] at bound
    simp only [Nat.pow_zero,Nat.one_mul] at bound
    have cap : 2^p*copies xs w e (fun h => h) d 0 ≤ (p*2^p)*z^d := by
      change _ ≤ _*(total w xs)^d
      have := Nat.le_trans bound (Nat.add_le_add_right upper _)
      omega
    have reduced : copies xs w e (fun h => h) d 0 ≤ p*z^d :=
      Nat.le_of_mul_le_mul_left (c := 2^p) (by simpa only [Nat.mul_assoc,Nat.mul_comm p] using cap) (by exact Nat.pow_pos (by decide))
    have scaledBound := Nat.mul_le_mul_left z reduced
    have mom := first_moment xs w e d 0
    change z*copies xs w e (fun h => h) d 0=z^d*(0*z+d*s) at mom
    rw [mom,Nat.zero_mul,Nat.zero_add] at scaledBound
    apply Nat.le_of_mul_le_mul_left (c := z^d) _ (Nat.pow_pos pos)
    calc
      _ ≤ z*(p*z^d) := scaledBound
      _ = _ := by ac_rfl
  · have allZero : ∀ x ∈ xs, w x=0 := by
      intro x hx
      have small := term_le xs w x hx
      change _≤z at small
      omega
    have zero := total_zero xs (fun x => w x*e x) (by intro x hx; simp [allZero x hx])
    rw [zero,Nat.mul_zero]; exact Nat.zero_le _

end

/-- The cold rational weight with the common denominator cleared at a loss cap. -/
def coldWeight (a b m x : Nat) := a^x*b^(m-x)

theorem cold_tangent (a b m x j : Nat) (cold : 2*a≤b) (cap : j≤m) :
    (j+1)*coldWeight a b m j ≤ coldWeight a b m x+x*coldWeight a b m j := by
  by_cases le : x≤j
  · obtain ⟨d,rfl⟩ : ∃ d, j=x+d := ⟨j-x, by omega⟩
    have linear (i : Nat) : i+1≤2^i := by
      induction i with
      | zero => decide
      | succ i ih => rw [Nat.pow_succ]; omega
    have bound : (d+1)*a^d≤b^d := by
      calc
        _ ≤ 2^d*a^d := Nat.mul_le_mul_right _ (linear d)
        _ = (2*a)^d := (Nat.mul_pow ..).symm
        _ ≤ b^d := Nat.pow_le_pow_left cold _
    have step : (d+1)*coldWeight a b m (x+d)≤coldWeight a b m x := by
      unfold coldWeight
      have split : m-x=d+(m-(x+d)) := by omega
      rw [Nat.pow_add a x d,split,Nat.pow_add b d]
      calc
        _ = (a^x*b^(m-(x+d)))*((d+1)*a^d) := by ac_rfl
        _ ≤ (a^x*b^(m-(x+d)))*b^d := Nat.mul_le_mul_left _ bound
        _ = _ := by ac_rfl
    calc
      _ = (d+1)*coldWeight a b m (x+d)+x*coldWeight a b m (x+d) := by
        rw [←Nat.add_mul]; congr 1; omega
      _ ≤ _ := Nat.add_le_add_right step _
  · exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega : j+1≤x)) (Nat.le_add_left _ _)

private theorem cold_copies (xs : List α) (w e : α → Nat) (a b m cap : Nat)
    (bounded : ∀ x ∈ xs, e x≤m) (d t : Nat) (room : t+d*m≤cap) :
    copies xs w e (coldWeight a b cap) d t =
    (a^t*b^(cap-(t+d*m)))*(total (fun x => w x*coldWeight a b m (e x)) xs)^d := by
  induction d generalizing t with
  | zero => simp [copies,coldWeight]
  | succ d ih =>
    simp only [Nat.succ_mul] at room ⊢
    let rest := (total (fun x => w x*coldWeight a b m (e x)) xs)^d
    let common := a^t*b^(cap-(t+(d*m+m)))
    calc
      _ = total (fun x => (common*rest)*(w x*coldWeight a b m (e x))) xs := by
        unfold copies
        apply total_congr; intro x hx
        have size := bounded x hx
        rw [ih (t+e x) (by omega)]
        have split : cap-(t+e x+d*m)=(cap-(t+(d*m+m)))+(m-e x) := by omega
        simp only [common,rest,coldWeight,Nat.pow_add a t (e x),split,Nat.pow_add]
        ac_rfl
      _ = _ := by rw [total_mul,Nat.pow_succ]; dsimp only [common,rest]; ac_rfl

/-- At any rational upper bound j/d on mean old loss, the finite normalization
dominates the corresponding rational cold activity to power j. All denominators
are cleared. Zero-mass outcomes and nonidentical loss multiplicities are allowed. -/
theorem cold_mean_normalization (xs : List α) (w e : α → Nat) (a b m d j : Nat)
    (cold : 2*a≤b) (zp : 0<total w xs) (cap : j≤d*m)
    (bounded : ∀ x ∈ xs, e x≤m)
    (mean : d*total (fun x => w x*e x) xs ≤ j*total w xs) :
    (total w xs)^d*coldWeight a b (d*m) j ≤
      (total (fun x => w x*coldWeight a b m (e x)) xs)^d := by
  let z := total w xs
  let base := coldWeight a b (d*m) j
  have first : copies xs w e (fun h => h) d 0 ≤ j*z^d := by
    apply Nat.le_of_mul_le_mul_left (c := z) _ zp
    calc
      _ = z^d*(d*total (fun x => w x*e x) xs) := by
        simpa only [z,Nat.zero_mul,Nat.zero_add] using first_moment xs w e d 0
      _ ≤ z^d*(j*z) := Nat.mul_le_mul_left _ mean
      _ = _ := by ac_rfl
  have tangentBound := monotone xs w e (fun _ => (j+1)*base)
    (fun h => coldWeight a b (d*m) h+base*h)
    (fun h => by simpa only [base,Nat.mul_comm h] using cold_tangent a b (d*m) h j cold cap) d 0
  rw [constant,additive,scaled,cold_copies xs w e a b m (d*m) bounded d 0 (by omega)] at tangentBound
  simp only [Nat.zero_add,Nat.sub_self,Nat.pow_zero,Nat.mul_one,Nat.one_mul] at tangentBound
  have lin := Nat.mul_le_mul_left base first
  have h := Nat.le_trans tangentBound (Nat.add_le_add_left lin _)
  change ((j+1)*base)*z^d ≤ _+base*(j*z^d) at h
  have eq : ((j+1)*base)*z^d=z^d*base+base*(j*z^d) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]; ac_rfl
  rw [eq] at h
  exact Nat.le_of_add_le_add_right h

end RobustLift.Dyadic
