import PositiveTriangleBankPolynomials

/-! Exact fifteen-row counts in two independent sign banks with one shared pivot sign. -/
namespace PauliBank

abbrev Bin := Fin 16

/-- The weights before normalization of fifteen independent Bernoulli trials. -/
def countWeight (hit miss : ℝ) (i : Bin) : ℝ :=
  (Nat.choose 15 i.val : ℝ) * hit^i.val * miss^(15-i.val)

def rawCost (hit₁ miss₁ hit₂ miss₂ : ℝ) : ℝ :=
  ∑ i : Bin, countWeight hit₁ miss₁ i *
    ∑ j : Bin, countWeight hit₂ miss₂ j * (min i.val j.val : ℕ)

noncomputable def bankCost (x y : ℝ) : ℝ :=
  rawCost (1+x) (3-x) (1+y) (3-y) / (30*4^30)

/-- The sign is chosen once, after taking the product of the two conditional bank laws. -/
noncomputable def sharedCost (x y : ℝ) : ℝ := (bankCost x y + bankCost (-x) (-y)) / 2

theorem pivot_optimized (i j : Nat) : min i j = if i ≤ j then i else j := by
  split_ifs with h
  · exact Nat.min_eq_left h
  · exact Nat.min_eq_right (by omega)

/-- This is the expectation of the smaller count divided by all thirty printed clauses. -/
theorem binomial_cost (x y : ℝ) :
    bankCost x y =
      (∑ i : Bin, countWeight ((1+x)/4) (1-(1+x)/4) i *
        ∑ j : Bin, countWeight ((1+y)/4) (1-(1+y)/4) j * (min i.val j.val : ℕ)) / 30 := by
  have mass (t : ℝ) (i : Bin) :
      countWeight ((1+t)/4) (1-(1+t)/4) i = countWeight (1+t) (3-t) i / 4^15 := by
    rw [show 1-(1+t)/4=(3-t)/4 by ring]
    simp only [countWeight,div_pow]
    have e : i.val + (15-i.val) = 15 := by omega
    rw [←e, pow_add]
    simp only [e]
    ring
  simp_rw [mass]
  unfold bankCost rawCost
  simp_rw [div_mul_eq_mul_div,← Finset.sum_div]
  simp only [←mul_div_assoc,div_mul_eq_mul_div,div_div,← Finset.sum_div]
  ring

theorem swap_cost (x y : ℝ) : bankCost x y = bankCost y x := by
  unfold bankCost rawCost
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.min_comm]
  ring

theorem shared_swap (x y : ℝ) : sharedCost x y = sharedCost y x := by
  unfold sharedCost
  rw [swap_cost x y,swap_cost (-x) (-y)]

theorem shared_flip (x y : ℝ) : sharedCost (-x) (-y) = sharedCost x y := by
  simp only [sharedCost,neg_neg]
  ring

structure Linear where
  x : Int
  y : Int
  z : Int
  deriving Repr

def Linear.value (l : Linear) (x y z : ℝ) := (l.x:ℝ)*x + (l.y:ℝ)*y + (l.z:ℝ)*z

def Linear.apply (l : Linear) {n : Nat} (p : Triangle n) :=
  Triangle.linear l.x l.y l.z p

def Linear.power (l : Linear) {d : Nat} (p : Triangle d) : (n : Nat) → Triangle (d+n)
  | 0 => p
  | n+1 => l.apply (l.power p n)

theorem Linear.eval_power (l : Linear) (x y z : ℝ) {d : Nat} (p : Triangle d) (n : Nat) :
    Triangle.eval x y z (l.power p n) = (l.value x y z)^n * Triangle.eval x y z p := by
  induction n with
  | zero => simp [Linear.power]
  | succ n ih =>
    simp only [Linear.power,Linear.apply,Triangle.eval_linear,ih,Linear.value,pow_succ]
    ring

def Triangle.zero : (n : Nat) → Triangle n
  | 0 => .base 0
  | n+1 => .next (Row.zero _) (Triangle.zero n)

theorem Triangle.eval_zero (x y z : ℝ) (n : Nat) : Triangle.eval x y z (Triangle.zero n) = 0 := by
  induction n with
  | zero => simp [Triangle.zero,Triangle.eval]
  | succ n ih => simp [Triangle.zero,Triangle.eval,ih]

def triangleSum {n k : Nat} (f : Fin k → Triangle n) : Triangle n :=
  (List.ofFn f).foldr Triangle.add (Triangle.zero n)

theorem eval_triangleSum (x y z : ℝ) {n k : Nat} (f : Fin k → Triangle n) :
    Triangle.eval x y z (triangleSum f) = ∑ i, Triangle.eval x y z (f i) := by
  have aux (ps : List (Triangle n)) :
      Triangle.eval x y z (ps.foldr Triangle.add (Triangle.zero n)) =
        (ps.map (Triangle.eval x y z)).sum := by
    induction ps with
    | nil => simp [Triangle.eval_zero]
    | cons a as ih => simp [ih]
  rw [triangleSum,aux,List.map_ofFn,List.sum_ofFn]
  rfl

def weightedTerm {d : Nat} (hit miss : Linear) (i : Bin) (p : Triangle d) : Triangle (d+15) :=
  have h : d+i.val+(15-i.val) = d+15 := by omega
  h ▸ (Triangle.scale (Nat.choose 15 i.val) (miss.power (hit.power p i.val) (15-i.val)))

theorem eval_weightedTerm (x y z : ℝ) {d : Nat} (hit miss : Linear) (i : Bin) (p : Triangle d) :
    Triangle.eval x y z (weightedTerm hit miss i p) =
      countWeight (hit.value x y z) (miss.value x y z) i * Triangle.eval x y z p := by
  have recast {d e : Nat} (h : d=e) (p : Triangle d) :
      Triangle.eval x y z (h ▸ p) = Triangle.eval x y z p := by cases h; rfl
  unfold weightedTerm
  rw [recast,Triangle.eval_scale,Linear.eval_power,Linear.eval_power,countWeight]
  push_cast
  ring

def costTriangle (h₁ m₁ h₂ m₂ : Linear) : Triangle 30 :=
  let terms := fun j : Bin => weightedTerm h₂ m₂ j (.base 1)
  triangleSum fun i : Bin => weightedTerm h₁ m₁ i
    (triangleSum fun j : Bin => Triangle.scale (min i.val j.val : Nat) (terms j))

theorem eval_costTriangle (x y z : ℝ) (h₁ m₁ h₂ m₂ : Linear) :
    Triangle.eval x y z (costTriangle h₁ m₁ h₂ m₂) =
      rawCost (h₁.value x y z) (m₁.value x y z) (h₂.value x y z) (m₂.value x y z) := by
  simp only [costTriangle,eval_triangleSum,eval_weightedTerm,Triangle.eval_scale,Triangle.eval,
    Int.cast_one,mul_one,Int.cast_natCast,rawCost]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

end PauliBank
