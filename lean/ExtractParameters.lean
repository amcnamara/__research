import ExtractExtension
import Mathlib.Data.Nat.Log

/-! An explicit schedule from the fixed reader threshold and polynomial
exponent. Quadratic padding in a length including both constants eliminates
any nonuniform table of small inputs. -/
namespace PublicExtraction
open Finset
open scoped BigOperators
noncomputable section
set_option linter.unusedSectionVars false


namespace Schedule

open Source

def nextPower (u : ℕ) := 2^Nat.clog 2 u

theorem ceil_le (u : ℕ) : u ≤ nextPower u := Nat.le_pow_clog (by decide) _

theorem ceil_lt (u : ℕ) (hu : 1 < u) : nextPower u < 2*u := by
  have hp := Nat.clog_pos (by decide : 1<2) hu
  have he : nextPower u = 2 * 2^(Nat.clog 2 u - 1) := by
    unfold nextPower
    rw [← pow_succ',Nat.sub_add_cancel hp]
  rw [he]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_pred_clog_lt_self (by decide) hu) (by decide)

theorem ceil_upper (u : ℕ) : nextPower u ≤ 2*(u+1) := by
  by_cases h : 1 < u
  · exact le_trans (ceil_lt u h).le (by omega)
  · simp only [nextPower,Nat.clog_of_right_le_one (le_of_not_gt h),pow_zero]; omega

def q (n : ℕ) := nextPower (n+2)
def fieldSize (n : ℕ) := if n=3 then 3 else nextPower n
def tagTerms (n : ℕ) := max 3 ((Nat.clog 2 (n+1))^2 - 1)
def widthTag (n : ℕ) := 1 + tagTerms n * fieldSize n

theorem widthTag_ge (n : ℕ) : 1+n ≤ widthTag n := by
  have hf : n ≤ fieldSize n := by unfold fieldSize; split; omega; exact ceil_le _
  have hp : 1 ≤ tagTerms n := le_trans (by decide : 1 ≤ 3) (le_max_left _ _)
  exact Nat.add_le_add_left (hf.trans (Nat.le_mul_of_pos_left _ hp)) _

/-- Up to an increase of the fixed exponent, the reciprocal bias and
conditional expected time are both bounded by price. -/
def price (e n : ℕ) := (n+2)^e
def reps (e n : ℕ) := 64 * q n * price e n
def steps (e n : ℕ) := 4 * price e n * price e n
def ell (e n : ℕ) := Nat.clog 2 (4 * widthTag n * (reps e n)^2)
def lengthBase (cutoff e n : ℕ) := n + cutoff + (144 + 79*e)
def limit (cutoff e n : ℕ) := (lengthBase cutoff e n)^2

def Fits (b v d : ℕ) := v ≤ b^d
namespace Fits

variable {b x y i j : ℕ}

theorem lit (hb : 2 ≤ b) (c : ℕ) : Fits b c c := (Nat.lt_pow_self hb).le

theorem add (h : Fits b x i) (k : Fits b y j) (hb : 2 ≤ b) :
    Fits b (x+y) (i+j+1) := by
  have h₁ := le_trans h (Nat.pow_le_pow_right (show b>0 by omega) (Nat.le_add_right i j))
  have h₂ := le_trans k (Nat.pow_le_pow_right (show b>0 by omega) (Nat.le_add_left j i))
  unfold Fits
  rw [pow_succ]
  exact le_trans (show x+y ≤ b^(i+j)*2 by omega) (Nat.mul_le_mul_left _ hb)

theorem mul (h : Fits b x i) (k : Fits b y j) : Fits b (x*y) (i+j) := by
  unfold Fits; rw [pow_add]; exact Nat.mul_le_mul h k

theorem raise (h : Fits b x i) (t : ℕ) : Fits b (x^t) (i*t) := by
  unfold Fits; rw [pow_mul]; exact Nat.pow_le_pow_left h _

theorem ceil (h : Fits b x i) (hb : 2 ≤ b) (hx : 1 < x) :
    Fits b (nextPower x) (i+1) := by
  unfold Fits
  rw [pow_succ']
  exact (ceil_lt x hx).le.trans (Nat.mul_le_mul hb h)

theorem count_bound (hb : 2 ≤ b) (hn : Fits b x 1) (hk : Fits b y 2) :
    Fits b (count x y) 76 := by
  have h₁ := lit hb 1
  have h₂ := lit hb 2
  have h₃ := lit hb 3
  have hd : Fits b (D y) 12 :=
    (h₂.mul ((hk.mul (hk.add h₁ hb)).add h₁ hb)).add h₁ hb
  have hdd := hd.mul hd
  have hx := hn.add h₁ hb
  exact h₃.add (hn.add ((hn.mul hx).add
    ((hdd.mul (hx.mul hd)).add (hdd.mul hn) hb) hb) hb) hb

end Fits

theorem base_le_count (n b : ℕ) : b ≤ count n (b^2) := by
  let m := D (b^2)
  have hd : b ≤ m := by
    have he : b^2 ≤ b^2 * (b^2+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    unfold m D
    nlinarith
  have hp : 0 < m := by unfold m D; omega
  have hu := Nat.le_mul_of_pos_left m (Nat.mul_pos (Nat.mul_pos hp hp) (Nat.succ_pos n))
  rw [mul_assoc (m*m)] at hu
  change m ≤ m*m*((n+1)*m) at hu
  change b ≤ 3 + (n + (n*(n+1) + (m*m*((n+1)*m)+m*m*n)))
  omega

theorem integer_gap (c e n : ℕ) :
    reps e (count n (limit c e n)) ≤ 2^(limit c e n) := by
  let b := lengthBase c e n
  have hb : 2 ≤ b := by unfold b lengthBase; omega
  have hn : Fits b n 1 := by unfold Fits b lengthBase; rw [pow_one]; omega
  have hk : Fits b (limit c e n) 2 := le_rfl
  have hc := (Fits.count_bound hb hn hk).add (Fits.lit hb 2) hb
  have h : Fits b (reps e (count n (limit c e n))) (144+79*e) :=
    ((Fits.lit hb 64).mul (hc.ceil hb (by omega))).mul (hc.raise e)
  have ha : 144+79*e ≤ b := by unfold b lengthBase; omega
  apply le_trans h
  apply le_trans (Nat.pow_le_pow_right (by omega : b > 0) ha)
  unfold limit
  rw [pow_two, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le _

#print axioms integer_gap

theorem q_pos (n : ℕ) : 0 < q n := by
  have h := ceil_le (n+2)
  unfold q; omega

instance qi (n : ℕ) : NeZero (q n) := ⟨(q_pos n).ne'⟩

theorem price_pos (e n : ℕ) : 0 < price e n := by unfold price; positivity

theorem reps_pos (e n : ℕ) : 0 < reps e n :=
  Nat.mul_pos (Nat.mul_pos (by decide) (q_pos n)) (price_pos _ _)

theorem steps_pos (e n : ℕ) : 0 < steps e n :=
  Nat.mul_pos (Nat.mul_pos (by decide) (price_pos _ _)) (price_pos _ _)

def margin (e n : ℕ) : ℝ := 1/(price e n : ℝ)
def threshold (e n : ℕ) : ℝ := 1/(reps e n : ℝ)

theorem margin_pos (e n : ℕ) : 0 < margin e n :=
  one_div_pos.mpr (by exact_mod_cast price_pos e n)

theorem threshold_pos (e n : ℕ) : 0 < threshold e n :=
  one_div_pos.mpr (by exact_mod_cast reps_pos e n)

theorem time_spec (e n : ℕ) : 4*(price e n : ℝ) ≤ margin e n * steps e n := by
  have hp : (0:ℝ) < price e n := by exact_mod_cast price_pos e n
  unfold margin steps
  push_cast
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]

theorem cutoff_spec (c e n : ℕ) : 1/(2:ℝ)^(limit c e n) ≤
    threshold e (count n (limit c e n)) := by
  exact one_div_le_one_div_of_le (by exact_mod_cast reps_pos _ _)
    (by exact_mod_cast integer_gap c e n)

theorem table_spec (e n : ℕ) :
    4 * (widthTag n : ℝ) ≤ 2^(ell e n) * (threshold e n)^2 := by
  have hp : (0:ℝ) < reps e n := by exact_mod_cast reps_pos e n
  unfold threshold
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast (show 4*widthTag n * (reps e n)^2 ≤ 2^(ell e n) from ceil_le _)

theorem gap_spec (e n : ℕ) :
    3 * threshold e n ≤ 3/4 * margin e n * (3/(32*q n)) := by
  have hp : (0:ℝ) < price e n := by exact_mod_cast price_pos e n
  have hq : (0:ℝ) < q n := by exact_mod_cast q_pos n
  unfold threshold margin reps
  push_cast
  rw [← mul_div_assoc,mul_one,div_mul_div_comm,mul_one,div_mul_div_comm,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos hp hq]

theorem many_spec (e n : ℕ) : 1 ≤ (reps e n:ℝ)*threshold e n := by
  unfold threshold
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by exact_mod_cast reps_pos e n),one_mul]

#print axioms table_spec
#print axioms gap_spec
end Schedule
end
end PublicExtraction
