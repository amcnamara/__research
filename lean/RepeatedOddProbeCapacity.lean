import Std.Tactic

/-! Selecting sparse parity tests with repetition. Split the support
    into the four points touched by the step and all remaining points.
    The quantities below use integers scaled by the target number s. -/
namespace RepeatedOddProbeCapacity

def excess (s t x : Nat) := s*x - t

def energy (s t : Nat) (xs : List Nat) :=
  (xs.map fun x => excess s t x * excess s t x).sum

def price (s t : Nat) (xs : List Nat) := (xs.map (excess s t)).sum

theorem selected (s t x : Nat) (h : 1 ≤ s) :
    excess s (t+1) (x+1) * excess s (t+1) (x+1) + 2 * excess s t x ≤
    excess s t x * excess s t x + (s-1)*(s-1) + 2*s*excess s t x := by
  have bound : excess s (t+1) (x+1) ≤ excess s t x + (s-1) := by
    simp only [excess, Nat.mul_add, Nat.mul_one]
    omega
  have hh := Nat.mul_le_mul bound bound
  have e : (s-1) * excess s t x + excess s t x = s * excess s t x := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (excess s t x) (s-1)] at hh
  rw [Nat.mul_assoc 2 s]
  omega

theorem skipped (s t x : Nat) :
    excess s (t+1) x * excess s (t+1) x + 2 * excess s t x ≤
    excess s t x * excess s t x + 1 := by
  by_cases h : s*x ≤ t
  · simp [excess, Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (Nat.le.step h)]
  · have e : excess s t x = excess s (t+1) x + 1 := by
      unfold excess
      omega
    simp only [e, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

theorem takeAll (s t : Nat) (xs : List Nat) (h : 1 ≤ s) :
    energy s (t+1) (xs.map Nat.succ) + 2*price s t xs ≤
    energy s t xs + xs.length*((s-1)*(s-1)) + 2*s*price s t xs := by
  induction xs with
  | nil => simp [energy, price]
  | cons x xs ih =>
    have hx := selected s t x h
    simp only [energy, price, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul xs.length, Nat.succ_eq_add_one, Nat.mul_add] at ih ⊢
    omega

theorem skipAll (s t : Nat) (xs : List Nat) :
    energy s (t+1) xs + 2*price s t xs ≤ energy s t xs + xs.length := by
  induction xs with
  | nil => simp [energy, price]
  | cons x xs ih =>
    have hx := skipped s t x
    simp only [energy, price, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add] at ih ⊢
    omega

theorem step (s t : Nat) (xs ys : List Nat) (h : 1 ≤ s) (four : xs.length = 4)
    (cheap : s * price s t xs ≤ price s t xs + price s t ys) :
    energy s (t+1) (xs.map Nat.succ) + energy s (t+1) ys ≤
    energy s t xs + energy s t ys + (4*((s-1)*(s-1)) + ys.length) := by
  have u := takeAll s t xs h
  have v := skipAll s t ys
  rw [four, Nat.mul_assoc 2 s] at u
  omega

theorem strictlyMore (s t C x : Nat) (h : 1 ≤ s)
    (late : (s-1)*(s-1)*C < t)
    (bounded : excess s t x * excess s t x ≤ t*C) :
    (s-1)*x < t := by
  apply Nat.lt_of_not_le
  intro bad
  have total : (s-1)*x+x = s*x := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel h]
  have e : x ≤ excess s t x := by unfold excess; omega
  have a := Nat.le_trans bad (Nat.mul_le_mul_left (s-1) e)
  have b := Nat.mul_le_mul a a
  rw [Nat.mul_mul_mul_comm] at b
  have c := Nat.le_trans b (Nat.mul_le_mul_left ((s-1)*(s-1)) bounded)
  have tt : 0 < t := by omega
  have eq : (s-1)*(s-1)*(t*C) = t*((s-1)*(s-1)*C) := by ac_rfl
  rw [eq] at c
  exact Nat.not_lt_of_le c (Nat.mul_lt_mul_of_pos_left late tt)

#print axioms step
#print axioms strictlyMore
end RepeatedOddProbeCapacity
