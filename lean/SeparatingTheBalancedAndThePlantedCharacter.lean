import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Elementary inequalities for the four equal classes. -/
namespace PlantedCharacter

theorem split (a b c d : ℝ)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1)
    (bal : a + b + c + d = 0) :
    |a + b| + |a + c| + |a + d| ≤ 2 ∧
      |b - a| + |c - a| + |d - a| ≤ 4 := by
  rw [abs_le] at ha hb hc hd
  constructor
  · rcases le_total 0 (a+b) with h | h <;>
      rcases le_total 0 (a+c) with i | i <;>
      rcases le_total 0 (a+d) with j | j <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h, i, j] <;> linarith
  · rcases le_total 0 (b-a) with h | h <;>
      rcases le_total 0 (c-a) with i | i <;>
      rcases le_total 0 (d-a) with j | j <;>
      simp only [abs_of_nonneg, abs_of_nonpos, h, i, j] <;> linarith

theorem triple (x y z t : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (sum : x + y + z ≤ t) : x * y * z ≤ (t / 3)^3 := by
  have iden : 4 * (x + y + z)^3 - 108*x*y*z =
      (x + y - 2*z)^2 * (4*x + 4*y + z) + 27*z*(x-y)^2 := by ring
  have p : 0 ≤ 4*x + 4*y + z := by linarith
  have q : (x + y + z)^3 ≤ t^3 :=
    pow_le_pow_left₀ (by linarith) sum _
  have e : 0 ≤ 27*z := by linarith
  linarith [mul_nonneg (sq_nonneg (x+y-2*z)) p, mul_nonneg e (sq_nonneg (x-y))]

/-- After conditioning on a positive planted sign the two ideal
    contributions add, each with its own multiplicative error. -/
theorem conditioned (p q r s t δ : ℝ) (hp : -δ ≤ p) (hq : -δ ≤ q)
    (hr : |r| ≤ (p+2*δ)*t) (hs : |s| ≤ (q+2*δ)*t) (ht : t ≤ 1) (hd : 0 ≤ δ) :
    -4*δ ≤ (p+r)+(q+s) := by
  rw [abs_le] at hr hs
  have pp : 0 ≤ p + 2*δ := by linarith
  have qq : 0 ≤ q + 2*δ := by linarith
  linarith [mul_le_mul_of_nonneg_left ht pp, mul_le_mul_of_nonneg_left ht qq]

/-- Best choice between two fixed responses on a single entry. -/
theorem select (a b w : Bool) :
    2 * (if (if w then b else a) then 1 else 0 : ℕ) ≤
      (if a then 1 else 0) + (if b then 1 else 0) +
        (if a != b then 1 else 0) := by
  cases a <;> cases b <;> cases w <;> decide

/-- A physical flag for failure of the first response suffices. -/
theorem recover (a b : Bool) :
    2 * (if (if !a then b else a) then 1 else 0 : ℕ) =
      (if a then 1 else 0) + (if b then 1 else 0) +
        (if a != b then 1 else 0) := by
  cases a <;> cases b <;> decide

def switch (i j s t x : Bool) : Bool :=
  (((s && t) != ((s != i) && (t != j))) != x)

def reward (b : Bool) : ℤ := if b then 1 else 0

/-- Four times the gain on replacing one off-diagonal by a random end,
    conditional on both hit flags and the remaining parity difference. -/
theorem compareEnds (i j x : Bool) :
    2 * (reward (x != i) + reward (x != j))
      - (reward (switch i j false false x) + reward (switch i j false true x) +
        reward (switch i j true false x) + reward (switch i j true true x)) =
      if i && j then (if x then -2 else 2) else 0 := by
  cases i <;> cases j <;> cases x <;> decide

#print axioms select
#print axioms recover
#print axioms compareEnds
#print axioms split
#print axioms triple
#print axioms conditioned

end PlantedCharacter
