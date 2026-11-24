import PhysicalPnp.QuantumCoolingPinned
import Mathlib.Algebra.Order.Ring.Pow

/-! An open preparation of the signed unit-clause ensemble. Visit each
label bit once and overwrite it using its public preferred polarity and a
fresh block of fair coins. Previous label values may be discarded. -/
namespace PhysicalPnp.QuantumCoolingPinned

abbrev Tape (n d : ℕ) := Fin n → Bits d

def emit (want : Bool) (r : Bits d) : Bool :=
  if r=(fun _ => false) then !want else want

def draw (w : Bits n) (r : Tape n d) : Bits n := fun i => emit (w i) (r i)

theorem fair_bits (n d : ℕ) : Fintype.card (Tape n d)=2^(n*d) := by
  simp [Tape, Bits, Fintype.card_fun, pow_mul, Nat.mul_comm n d]

private theorem one_count (w y : Bool) (d : ℕ) :
    (∑ r : Bits d, if emit w r=y then (1:ℚ) else 0) =
      if y=w then (2:ℚ)^d-1 else 1 := by
  by_cases eq : y=w
  · subst y
    have point (r : Bits d) : (if emit w r=w then (1:ℚ) else 0)=1-(if r=(fun _ => false) then 1 else 0) := by
      by_cases zero : r=(fun _ => false) <;> cases w <;> simp [emit,zero]
    simp [point, Finset.sum_sub_distrib, Fintype.card_fun, Bits]
  · have point (r : Bits d) : (if emit w r=y then (1:ℚ) else 0)=if r=(fun _ => false) then 1 else 0 := by
      by_cases zero : r=(fun _ => false) <;> cases w <;> cases y <;> simp_all [emit]
    simp [point,eq]

/-- Literal probability under the uniform distribution on all n·d input coins. -/
def probability (w x : Bits n) (d : ℕ) : ℚ :=
  (∑ r : Tape n d, if draw w r=x then 1 else 0)/(Fintype.card (Tape n d):ℚ)

private theorem product_rule (w x : Bits n) (d : ℕ) :
    probability w x d=∏ i, (if x i=w i then ((2:ℚ)^d-1) else 1)/(2:ℚ)^d := by
  have eq (r : Tape n d) : (if draw w r=x then (1:ℚ) else 0) =
      ∏ i, if emit (w i) (r i)=x i then (1:ℚ) else 0 := by
    rw [Fintype.prod_ite_zero]
    simp [draw,funext_iff]
  unfold probability
  simp only [eq, ← Fintype.prod_sum (fun i (v : Bits d) => if emit (w i) v=x i then (1:ℚ) else 0),
    one_count, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [Tape, Bits, Fintype.card_fun]

def fugacity (d : ℕ) : ℚ := 1/((2:ℚ)^d-1)

theorem exact_bath (w x : Bits n) (d : ℕ) (pos : 0<d) :
    probability w x d=(fugacity d)^HotReadout.violations (formula w) x /
      Gibbs.partition (HotReadout.violations (formula w)) (fugacity d) := by
  have nonzero : (2:ℚ)^d≠0 := by positivity
  have larger : (1:ℚ)<2^d := one_lt_pow₀ (by norm_num) (Nat.ne_of_gt pos)
  have den : (∏ _ : Fin n, (1+fugacity d))=(1+fugacity d)^n := by simp
  rw [product_rule, weight, partition, ← den, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have difference : (2:ℚ)^d-1≠0 := sub_ne_zero.mpr larger.ne'
  have units : (1:ℚ)+fugacity d=(2:ℚ)^d/((2:ℚ)^d-1) := by
    unfold fugacity
    field_simp
  rw [units]
  by_cases hit : x i=w i <;> simp only [hit, if_true, if_false, fugacity] <;> field_simp

theorem success (w : Bits n) (d : ℕ) :
    probability w w d=(1-1/(2:ℚ)^d)^n := by
  rw [product_rule]
  simp [sub_div]

/-- One more than the binary logarithm of five times n suffices. -/
def depth (n : ℕ) := (5*n).log2+1

theorem tickets (n : ℕ) : 5*n≤2^(depth n) := Nat.le_of_lt Nat.lt_log2_self

theorem four_fifths (w : Bits n) : 4/5≤probability w w (depth n) := by
  rw [success]
  let D := (2:ℚ)^depth n
  have high : 5*(n:ℚ)≤D := by dsimp [D]; exact_mod_cast tickets n
  have dpos : 0<D := by dsimp [D]; positivity
  have atLeast : 1≤D := one_le_pow₀ (by norm_num)
  have small : (1:ℚ)/D≤1 := (div_le_one dpos).mpr atLeast
  have per : (n:ℚ)/D≤1/5 := (div_le_div_iff₀ dpos (by norm_num)).mpr (by linarith)
  have bern := one_add_mul_le_pow (a:=-(1/D)) (show -2≤-(1/D) by linarith) n
  have identity : (n:ℚ)*(1/D)=(n:ℚ)/D := by ring
  change 4/5≤(1-1/D)^n
  rw [sub_eq_add_neg]
  calc
    (4/5:ℚ) ≤ 1+(n:ℚ)*(-(1/D)) := by rw [mul_neg,identity]; linarith
    _ ≤ _ := bern

end PhysicalPnp.QuantumCoolingPinned
