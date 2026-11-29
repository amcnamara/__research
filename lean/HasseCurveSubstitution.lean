import HomogeneousProjectiveScores

/-! A bivariate expansion at a point with Hasse multiplicity k gains k factors on a curve
through that point. Both the coefficient operations and the substitution are explicit. -/
namespace HasseCurveSubstitution

open HomogeneousProjectiveScores

variable {K : Type} (R : Ops K)

def power (z : K) : Nat → K
  | 0 => R.one
  | n + 1 => R.mul z (power z n)

private theorem powerAdd (z : K) (a b : Nat) :
    power R z (a + b) = R.mul (power R z a) (power R z b) := by
  induction a with
  | zero => rw [Nat.zero_add, power, R.one_mul]
  | succ a ih => rw [Nat.succ_add, power, ih, power, R.assoc]

private theorem cross (x y z w : K) :
    R.mul (R.mul x y) (R.mul z w) = R.mul (R.mul x z) (R.mul y w) := by
  calc
    _ = R.mul x (R.mul (R.mul y z) w) := by rw [R.assoc x y _, R.assoc y z w]
    _ = R.mul x (R.mul (R.mul z y) w) := by rw [R.comm y z]
    _ = _ := by rw [R.assoc x z _, R.assoc z y w]

private theorem powerMul (z v : K) (b : Nat) :
    power R (R.mul z v) b = R.mul (power R z b) (power R v b) := by
  induction b with
  | zero => exact (R.one_mul _).symm
  | succ b ih =>
    simp only [power, ih]
    exact cross R _ _ _ _

structure Term (K : Type) where
  xDegree : Nat
  yDegree : Nat
  coefficient : K

def monomial (x y : K) (t : Term K) : K :=
  R.mul (R.mul (power R x t.xDegree) (power R y t.yDegree)) t.coefficient

def evaluate (x y : K) : List (Term K) → K
  | [] => R.zero
  | t :: tail => R.add (monomial R x y t) (evaluate x y tail)

/-- The list records the nonzero terms after translation to local coordinates. -/
def hasOrder (k : Nat) : List (Term K) → Prop
  | [] => True
  | t :: tail => k ≤ t.xDegree + t.yDegree ∧ hasOrder k tail

private theorem splitOrder {k n : Nat} (h : k ≤ n) : ∃ d, n = k + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    obtain ⟨d, e⟩ := ih
    exact ⟨d+1, congrArg Nat.succ e⟩

private theorem divideMonomial (u v : K) (k : Nat) (t : Term K)
    (h : k ≤ t.xDegree + t.yDegree) :
    ∃ w, monomial R u (R.mul u v) t = R.mul (power R u k) w := by
  obtain ⟨d, split⟩ := splitOrder h
  refine ⟨R.mul (power R u d) (R.mul (power R v t.yDegree) t.coefficient), ?_⟩
  calc
    _ = R.mul (power R u (t.xDegree+t.yDegree)) (R.mul (power R v t.yDegree) t.coefficient) := by
      unfold monomial
      rw [powerMul, powerAdd]
      repeat rw [R.assoc]
    _ = _ := by rw [split, powerAdd, R.assoc]

/-- In the polynomial ring take u = X - t and u*v = g(X) - g(t). This gives the required
power of X - t in the restricted polynomial, in every characteristic. -/
theorem curveMultiplicity (u v : K) (k : Nat) (terms : List (Term K))
    (order : hasOrder k terms) :
    ∃ w, evaluate R u (R.mul u v) terms = R.mul (power R u k) w := by
  induction terms with
  | nil => exact ⟨R.zero, (R.mul_zero _).symm⟩
  | cons t tail ih =>
    obtain ⟨a, ha⟩ := divideMonomial R u v k t order.1
    obtain ⟨b, hb⟩ := ih order.2
    exact ⟨R.add a b, by rw [evaluate, ha, hb, R.distrib]⟩

end HasseCurveSubstitution
