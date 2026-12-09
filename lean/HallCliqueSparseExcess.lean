import Std.Tactic

namespace HallCliqueSparseExcess

theorem rectangle_bound (a u v : Nat) :
    (a+1)*(a+1+u+v) ≤ (a+1+u)*(a+1+v) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  rw [Nat.mul_comm u a]
  omega

theorem small_shore {p q n a : Nat} (sum : p + q = n+1)
    (area : p*q < (a+1)*(n-a)) : p ≤ a ∨ q ≤ a := by
  by_cases hp : p ≤ a
  · exact Or.inl hp
  by_cases hq : q ≤ a
  · exact Or.inr hq
  let u := p-(a+1)
  let v := q-(a+1)
  have left : p = a+1+u := by dsimp [u]; omega
  have right : q = a+1+v := by dsimp [v]; omega
  have total : n-a = a+1+u+v := by omega
  rw [left, right, total] at area
  have bound := rectangle_bound a u v
  omega

theorem excess_bound (b e r : Nat) : (b+e+r)*e ≤ (e+r)*(b+e) := by
  simp only [Nat.add_mul, Nat.mul_add]
  rw [Nat.mul_comm e b]
  omega

theorem degree_excess {d n a : Nat} (hd : d ≤ n) (ha : a ≤ n) :
    n*(d-(n-a)) ≤ a*d := by
  by_cases low : d ≤ n-a
  · simp [Nat.sub_eq_zero_of_le low]
  let b := n-a
  let e := d-b
  let r := n-d
  have hn : n = b+e+r := by dsimp [b,e,r]; omega
  have hd' : d = b+e := by dsimp [b,e]; omega
  have ha' : a = e+r := by dsimp [b,e,r]; omega
  change n*e ≤ a*d
  calc n*e = (b+e+r)*e := congrArg (·*e) hn
       _ ≤ (e+r)*(b+e) := excess_bound b e r
       _ = a*d := by rw [← ha', ← hd']

theorem total_excess (ds : List Nat) {n a : Nat} (within : ∀ d ∈ ds, d ≤ n) (ha : a ≤ n) :
    n * (ds.map (fun d => d-(n-a))).sum ≤ a * ds.sum := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    have one := degree_excess (within d (by simp)) ha
    have rest := ih (fun x hx => within x (by simp [hx]))
    simpa only [List.map_cons, List.sum_cons, Nat.mul_add] using Nat.add_le_add one rest

#print axioms small_shore
#print axioms total_excess
end HallCliqueSparseExcess
