import PhysicalPnp.HotChain
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Independent copies of a path preserve the local degree. How many are
needed to distinguish its boundary parity with a relative partition meter?
The lower bound permits every fugacity between 3/4 and 1. -/

namespace PhysicalPnp.IndependentBathCopies

open HotChain (Spins energy partition)

def copies (n k : ℕ) (opposite : Bool) (z : ℚ) :=
  ∑ x : Fin k → Spins n, z^(∑ i, energy n opposite false (x i))

theorem factorizes (n k : ℕ) (b : Bool) (z : ℚ) :
    copies n k b z = (partition n b false z)^k := by
  simp only [copies, ← Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.prod_sum (fun _ : Fin k => fun x : Spins n => z^(energy n b false x))]
  simp [partition]

/-- The instrument may report any number from half to twice its true sum. -/
def Reports (total reading : ℚ) : Prop := total/2 ≤ reading ∧ reading ≤ 2*total

theorem same_report_iff {a b : ℚ} (pos : 0 ≤ b) (ordered : b ≤ a) :
    (∃ r, Reports a r ∧ Reports b r) ↔ a ≤ 4*b := by
  constructor
  · rintro ⟨_,ha,hb⟩
    linarith only [ha.1,hb.2]
  · intro h
    exact ⟨a/2, ⟨le_rfl, by linarith⟩, ⟨by linarith, by linarith⟩⟩

def q (n : ℕ) := 7^(n+1)

private theorem totals (n : ℕ) {z : ℚ} (low : 3/4 ≤ z) (high : z ≤ 1) :
    let a := partition n false false z
    let b := partition n true false z
    0 < b ∧ b ≤ a ∧ ((q n:ℚ)-1)*a ≤ ((q n:ℚ)+1)*b := by
  let a := partition n false false z
  let b := partition n true false z
  have gap : a-b=(1-z)^(n+1) := HotChain.gap ..
  have sum : a+b=(1+z)^(n+1) := HotChain.total ..
  have bp : 0 < b := Gibbs.partition_pos _ (by linarith)
  have D : 0 ≤ (1-z)^(n+1) := pow_nonneg (sub_nonneg.mpr high) _
  have hi := pow_le_pow_left₀ (show (0:ℚ) ≤ 7*(1-z) by exact mul_nonneg (by norm_num) (sub_nonneg.mpr high))
    (show 7*(1-z) ≤ 1+z by linarith) (n+1)
  rw [mul_pow, ← gap, ← sum] at hi
  have cast : (q n:ℚ) = (7:ℚ)^(n+1) := by simp [q]
  change 0<b ∧ b≤a ∧ _
  rw [cast]
  exact ⟨bp, by linarith only [D,gap], by nlinarith only [hi]⟩

/-- This single common answer is admissible for both boundary settings at
each permitted temperature and copy count. -/
theorem common_warm_reading (n k : ℕ) {z : ℚ} (low : 3/4 ≤ z) (high : z ≤ 1)
    (few : 8*k ≤ 3*(q n+1)) :
    Reports (copies n k false z) (copies n k false z / 2) ∧
    Reports (copies n k true z) (copies n k false z / 2) := by
  let a := partition n false false z
  let b := partition n true false z
  obtain ⟨bp,le,control⟩ := totals n low high
  change 0<b at bp
  change b≤a at le
  change ((q n:ℚ)-1)*a ≤ ((q n:ℚ)+1)*b at control
  have ap := bp.trans_le le
  let Q : ℚ := q n
  have qn : 1 ≤ q n := Nat.one_le_pow _ _ (by decide)
  have qpos : 1 ≤ Q := by dsimp [Q]; exact_mod_cast qn
  have qsum : 0 < Q+1 := by linarith
  have ratio : 1-2/(Q+1) ≤ b/a := by
    rw [le_div_iff₀ ap]
    have eq : 1-2/(Q+1) = (Q-1)/(Q+1) := by field_simp; ring
    rw [eq, div_mul_eq_mul_div, div_le_iff₀ qsum]
    simpa only [mul_comm b] using control
  have dn : 0 ≤ 1-2/(Q+1) := by have := (div_le_one qsum).mpr (show 2 ≤ Q+1 by linarith); linarith
  have powBound := pow_le_pow_left₀ dn ratio k
  have twole : -(2:ℚ) ≤ -(2/(Q+1)) := by have := (div_le_one qsum).mpr (show 2 ≤ Q+1 by linarith); linarith
  have bern := one_add_mul_le_pow (a := -(2/(Q+1))) twole k
  simp only [← sub_eq_add_neg, mul_neg] at bern
  have fk : 8*(k:ℚ) ≤ 3*(Q+1) := by dsimp [Q]; exact_mod_cast few
  have frac : (k:ℚ)*(2/(Q+1)) ≤ 3/4 := by rw [← mul_div_assoc, div_le_iff₀ qsum]; linarith only [fk]
  have quarter : (1:ℚ)/4 ≤ (b/a)^k := (show (1:ℚ)/4 ≤ 1-(k:ℚ)*(2/(Q+1)) by linarith only [frac]).trans
    (bern.trans powBound)
  rw [div_pow, le_div_iff₀ (pow_pos ap k)] at quarter
  have monotone := pow_le_pow_left₀ bp.le le k
  rw [factorizes, factorizes]
  change Reports (a^k) (a^k/2) ∧ Reports (b^k) (a^k/2)
  have nn := pow_nonneg ap.le k
  exact ⟨⟨le_rfl, by linarith⟩, ⟨by linarith only [monotone], by linarith only [quarter]⟩⟩

private theorem sharp_ratio (n : ℕ) :
    let a := partition n false false (3/4 : ℚ)
    let b := partition n true false (3/4 : ℚ)
    a/b = ((q n:ℚ)+1)/((q n:ℚ)-1) := by
  let a := partition n false false (3/4 : ℚ)
  let b := partition n true false (3/4 : ℚ)
  have gap : a-b=(1/4:ℚ)^(n+1) := by rw [show (1/4:ℚ) = 1-3/4 by norm_num]; exact HotChain.gap ..
  have sum : a+b=(7/4:ℚ)^(n+1) := by rw [show (7/4:ℚ) = 1+3/4 by norm_num]; exact HotChain.total ..
  have scale : (7/4:ℚ)^(n+1) = (q n:ℚ)*(1/4:ℚ)^(n+1) := by
    simp only [q, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]; norm_num
  have bp : 0 < b := Gibbs.partition_pos _ (by norm_num)
  have big : 1 < q n := Nat.one_lt_pow (by omega) (by decide)
  have qbig : (1:ℚ)<q n := by exact_mod_cast big
  change a/b = _
  apply (div_eq_div_iff bp.ne' (sub_pos.mpr qbig).ne').mpr
  rw [scale, ← gap] at sum
  linarith only [sum]

/-- Two times 7 to the number of bonds suffices at the lower end of the
temperature window. The constants bracket the exponential scale. -/
theorem enough (n : ℕ) :
    4*copies n (2*q n) true (3/4) < copies n (2*q n) false (3/4) := by
  let a := partition n false false (3/4 : ℚ)
  let b := partition n true false (3/4 : ℚ)
  let Q : ℚ := q n
  have big : 1 < q n := Nat.one_lt_pow (by omega) (by decide)
  have qbig : 1 < Q := by dsimp [Q]; exact_mod_cast big
  have bp : 0 < b := Gibbs.partition_pos _ (by norm_num)
  have ratio : a/b = 1+2/(Q-1) := by
    rw [sharp_ratio]
    change (Q+1)/(Q-1) = _
    apply (div_eq_iff (sub_pos.mpr qbig).ne').mpr
    rw [add_mul, div_mul_cancel₀ _ (sub_pos.mpr qbig).ne']
    ring
  have positive : 0 < 2/(Q-1) := div_pos (by norm_num) (sub_pos.mpr qbig)
  have bern := one_add_mul_le_pow (a := 2/(Q-1)) (by linarith) (2*q n)
  rw [← ratio] at bern
  have win : 4 < 1+((2*q n:ℕ):ℚ)*(2/(Q-1)) := by
    push_cast
    change 4 < 1+(2*Q)*(2/(Q-1))
    rw [← mul_div_assoc]
    have h : 3 < (2*Q*2)/(Q-1) := (lt_div_iff₀ (sub_pos.mpr qbig)).mpr (by linarith)
    linarith
  have contrast := win.trans_le bern
  rw [div_pow, lt_div_iff₀ (pow_pos bp _)] at contrast
  simpa only [factorizes] using contrast

theorem hundred_bonds (k : ℕ) (resolved : ¬ ∃ r,
    Reports (copies 99 k false (3/4)) r ∧ Reports (copies 99 k true (3/4)) r) :
    10^84 < k := by
  by_contra! small
  have limit : 8*10^84 ≤ 3*(q 99+1) := by norm_num [q]
  exact resolved ⟨_, common_warm_reading 99 k (by norm_num) (by norm_num) ((Nat.mul_le_mul_left 8 small).trans limit)⟩

end PhysicalPnp.IndependentBathCopies
