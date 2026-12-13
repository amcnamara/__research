import PrismLineSample

/-! Charge the excess cost of all heavily injured points once per line.
    Scale the severity and the threshold to the same integer denominator.
    Each entry of the list is one line, counted with multiplicity. -/
namespace PrismIncidentCost
open PrismSyndromeAnchorFilter
variable {ι : Type}

theorem one (z x cap u v : Nat) (h : z ≤ cap) :
    2*u*v*(z*(x-1)) ≤ u*u*(cap*z) + v*v*(x*(x-1)) := by
  have b := PrismLineSample.quadratic (u*z) (v*(x-1))
  rw [show 2*(u*z*(v*(x-1))) = 2*u*v*(z*(x-1)) by ac_rfl,
      show u*z*(u*z) = u*u*(z*z) by ac_rfl,
      show v*(x-1)*(v*(x-1)) = v*v*((x-1)*(x-1)) by ac_rfl] at b
  exact Nat.le_trans b (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h))
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.sub_le x 1))))

theorem aggregate (ls : List ι) (z x : ι → Nat) (cap u v : Nat)
    (h : ∀ i ∈ ls, z i ≤ cap) :
    2*u*v*total ls (fun i => z i*(x i-1)) ≤
      u*u*(cap*total ls z) + v*v*total ls (fun i => x i*(x i-1)) := by
  induction ls with
  | nil => simp [total]
  | cons i ls ih =>
    have b := one (z i) (x i) cap u v (h i (by simp))
    have c := ih (fun j hj => h j (by simp [hj]))
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at *
    omega

theorem excess (ls : List ι) (z x : ι → Nat) (cap t : Nat)
    (h : ∀ i ∈ ls, z i ≤ cap)
    (price : cap*total ls z*total ls (fun i => x i*(x i-1)) ≤ t*t) :
    total ls (fun i => z i*(x i-1)) ≤ t := by
  let a := cap*total ls z
  let b := total ls (fun i => z i*(x i-1))
  by_cases e : a = 0
  · have hz : total ls z = 0 := by
      rcases Nat.mul_eq_zero.mp e with f|f
      · have k := bound ls z cap h
        simpa [f] using k
      · exact f
    clear price e a b
    induction ls with
    | nil => simp [total]
    | cons i ls ih =>
      simp only [total, List.map_cons, List.sum_cons] at hz ⊢
      rw [show z i = 0 by omega, Nat.zero_mul, Nat.zero_add]
      exact ih (fun j hj => h j (by simp [hj])) (by simpa [total] using (show (ls.map z).sum = 0 by omega))
  have bnd := aggregate ls z x cap b a h
  have h2 := Nat.mul_le_mul_left a price
  rw [show a*(cap*total ls z*total ls (fun i => x i*(x i-1))) =
      a*a*total ls (fun i => x i*(x i-1)) by unfold a; ac_rfl] at h2
  change 2*b*a*b ≤ b*b*a + _ at bnd
  rw [show 2*b*a*b = 2*(b*b*a) by ac_rfl] at bnd
  have h3 : a*(b*b) ≤ a*(t*t) := by rw [Nat.mul_comm a (b*b)]; omega
  have h4 := Nat.le_of_mul_le_mul_left h3 (Nat.pos_of_ne_zero e)
  by_cases d : b ≤ t
  · exact d
  · have ht := Nat.lt_of_not_ge d
    have step := Nat.mul_lt_mul_of_pos_right ht (show 0 < b by omega)
    have weak := Nat.mul_le_mul_left t (Nat.le_of_lt ht)
    omega

theorem charge (ls : List ι) (z x : ι → Nat) (cap threshold : Nat)
    (h : ∀ i ∈ ls, z i ≤ cap)
    (price : cap*total ls z*total ls (fun i => x i*(x i-1)) ≤
      (threshold*total ls x)*(threshold*total ls x)) :
    total ls (fun i => z i*x i) ≤ total ls z + threshold*total ls x := by
  have hx := excess ls z x cap (threshold*total ls x) h price
  refine Nat.le_trans ?_ (Nat.add_le_add_left hx _)
  rw [← plus]
  clear hx price h
  induction ls with
  | nil => exact Nat.le_refl 0
  | cons i ls ih =>
    have b := Nat.mul_le_mul_left (z i) (show x i ≤ 1+(x i-1) by omega)
    rw [Nat.mul_add, Nat.mul_one] at b
    exact Nat.add_le_add b ih

#print axioms one
#print axioms aggregate
#print axioms excess
#print axioms charge
end PrismIncidentCost
