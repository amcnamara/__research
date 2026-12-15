import ExtractUniform

/-! Expand integer primitives down to comparisons and capped doubling.
Numerical loop totals, conditions and addressing use only unary counters.
Even an exponent obtained from the data never produces an unbounded word. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false

namespace Loop
open Schedule Source
variable {X Y : Type} {r : X → Env}


namespace Unary

/-- A bounded scan repeated once per input mark. Each update doubles the
current register until the cap is reached. -/
def doubles (y : ℕ) : ℕ → ℕ
  | 0 => min 1 y
  | n+1 => min (doubles y n + doubles y n) y

theorem doubles_eq (y n : ℕ) : doubles y n = min (2^n) y := by
  induction n with
  | zero => simp [doubles]
  | succ n ih =>
    rw [doubles,ih,pow_succ]
    omega

theorem count {u k : ℕ} (h : k ≤ u) (f : ℕ → ℕ)
    (a : ∀ i, i < k → f i = 1) (b : ∀ i, k ≤ i → f i = 0) :
    (∑ i : Fin u, f i.val) = k := by
  rw [Fin.sum_univ_eq_sum_range]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add]
  have h₁ : (∑ i ∈ range k, f i) = ∑ _i ∈ range k, 1 :=
    sum_congr rfl fun i hi => a i (mem_range.mp hi)
  have h₂ : (∑ i ∈ range r, f (k+i)) = 0 :=
    sum_eq_zero fun i _ => b _ (Nat.le_add_right _ _)
  simp [h₁,h₂]

def less (a b : Expr) := Expr.op .smaller a b
def cap (a b : Expr) := Expr.op .limited a b
def add (a b : Expr) := Expr.total (.const 2) (.cond .top (.old b) (.old a))
def mul (a b : Expr) := Expr.total a (.old b)
def minus (a b : Expr) := Expr.total a (.cond (less .top (.old b)) (.const 0) (.const 1))
def div (a b : Expr) :=
  Expr.cond (less (.const 0) b)
    (.total a (.cond (less (.old a) (mul (add .top (.const 1)) (.old b)))
      (.const 0) (.const 1))) (.const 0)
def rem (a b : Expr) := minus a (mul b (div a b))
def width (a : Expr) := Expr.total a (less (cap .top (.old a)) (.old a))
def rounded (a : Expr) := cap (width a) (mul (.const 2) (add a (.const 1)))
def test (a b : Expr) := rem (div a (cap b (add a (.const 1)))) (.const 2)

variable (a b : Expr) (v : Env)

@[simp] theorem less_eval : (less a b).eval v = flag (a.eval v < b.eval v) := rfl
@[simp] theorem cap_eval : (cap a b).eval v = min (2^(a.eval v)) (b.eval v) := rfl

@[simp] theorem add_eval : (add a b).eval v = a.eval v + b.eval v := by
  simp only [add,Expr.eval,Env.pop_push]
  change (∑ i : Fin 2, if i.val = 1 then b.eval v else a.eval v) = _
  rw [Fin.sum_univ_eq_sum_range (fun i => if i=1 then b.eval v else a.eval v)]
  simp [sum_range_succ]

@[simp] theorem mul_eval : (mul a b).eval v = a.eval v * b.eval v := by
  simp [mul,Expr.eval]

theorem at_least (u k : ℕ) : (∑ i : Fin u, if i.val<k then 0 else (1:ℕ)) = u-k := by
  have e : (∑ i : Fin u, if i.val<k then 0 else (1:ℕ)) +
      (∑ i : Fin u, if i.val<min u k then 1 else (0:ℕ)) = u := by
    rw [← sum_add_distrib]
    have h (i : Fin u) : (if i.val<k then 0 else (1:ℕ)) +
        (if i.val<min u k then 1 else 0) = 1 := by split_ifs <;> omega
    simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
  rw [count (Nat.min_le_left u k) (fun i => if i < min u k then 1 else 0)
    (fun _ hi => if_pos hi) (fun _ hi => if_neg (not_lt.mpr hi))] at e
  omega

@[simp] theorem minus_eval : (minus a b).eval v = a.eval v - b.eval v := by
  simp only [minus,Expr.eval,less_eval,Env.pop_push,flag_eq]
  exact at_least _ _

theorem divide_formula (x y : ℕ) (hy : 0<y) :
    (∑ i : Fin x, if x < (i.val + 1)*y then 0 else (1:ℕ)) = x/y := by
  exact count (Nat.div_le_self x y) (fun i => if x<(i+1)*y then 0 else 1)
    (fun _ hi => if_neg (not_lt.mpr ((Nat.le_div_iff_mul_le hy).mp hi)))
    (fun i hi => if_pos <| lt_of_not_ge fun le =>
      (Nat.not_succ_le_self i) (((Nat.le_div_iff_mul_le hy).mpr le).trans hi))

@[simp] theorem div_eval : (div a b).eval v = a.eval v / b.eval v := by
  unfold div
  rw [Expr.eval]
  simp only [less_eval,flag_eq]
  by_cases h : 0 < b.eval v
  · rw [if_pos (show (Expr.const 0).eval v < b.eval v from h),Expr.eval]
    simp only [Expr.eval,less_eval,mul_eval,add_eval,Env.pop_push,flag_eq]
    exact divide_formula _ _ h
  · have hb : b.eval v = 0 := by omega
    simp [hb,Expr.eval]

@[simp] theorem rem_eval : (rem a b).eval v = a.eval v % b.eval v := by
  simp [rem,Nat.mod_eq_sub_mul_div]

theorem width_count (u : ℕ) :
    (∑ i : Fin u, flag (min (2^i.val) u < u)) = Nat.clog 2 u := by
  have h : Nat.clog 2 u ≤ u :=
    (Nat.le_pow_iff_clog_le (by decide)).mp (Nat.lt_pow_self (by decide)).le
  apply count h (fun i => flag (min (2^i) u < u))
  · intro i hi
    exact (flag_eq _).mpr <| lt_of_le_of_lt (min_le_left _ _)
      (lt_of_not_ge (mt (Nat.le_pow_iff_clog_le (by decide)).mp (not_le.mpr hi)))
  · intro i hi
    have he := (Nat.le_pow_iff_clog_le (by decide)).mpr hi
    simp [min_eq_right he,flag]

@[simp] theorem width_eval : (width a).eval v = Nat.clog 2 (a.eval v) := by
  simp only [width,Expr.eval,Op.doOp,Env.pop_push]
  exact width_count _

@[simp] theorem rounded_eval : (rounded a).eval v = nextPower (a.eval v) := by
  simp only [rounded,cap_eval,mul_eval,add_eval,width_eval]
  exact min_eq_left (ceil_upper _)

theorem test_formula (x y : ℕ) : (x / min (2^y) (x+1))%2 = (x.testBit y).toNat := by
  have hd : x / min (2^y) (x+1) = x / 2^y := by
    by_cases h : 2^y ≤ x+1
    · rw [min_eq_left h]
    rw [min_eq_right (le_of_not_ge h),Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]
  rw [hd,Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x / 2^y) with h|h <;> rw [h] <;> decide

@[simp] theorem test_eval : (test a b).eval v = ((a.eval v).testBit (b.eval v)).toNat := by
  simp only [test,rem_eval,div_eval,cap_eval,add_eval]
  exact test_formula _ _

#print axioms doubles_eq
#print axioms test_eval

end Unary
end Loop
end
end PublicExtraction
