import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite event bounds for an adaptive common condition. Branches can
overlap. Instead of selecting a strategy for resolving ties, apply the
rules bottom up to the event admitting any successful continuation. -/
namespace FreshOnes
open Finset
open scoped Classical

variable {I X : Type*}

/-- No assumption on the distribution after the witness picks a child. -/
theorem cover (μ : X → ℝ) (hn : ∀ x, 0 ≤ μ x) (E : Finset X)
    (A : Finset I) (events : I → Finset X)
    (all : ∀ x ∈ E, ∃ i ∈ A, x ∈ events i) :
    ∑ x ∈ E, μ x ≤ ∑ i ∈ A, ∑ x ∈ events i, μ x := by
  let f (x : X) (i : I) := if x ∈ events i then μ x else 0
  have nn (x : X) (i : I) : 0 ≤ f x i := by unfold f; split; exact hn x; exact le_rfl
  calc
    _ ≤ ∑ x ∈ E, ∑ i ∈ A, f x i := by
      refine sum_le_sum (fun x hx => ?_)
      obtain ⟨i,hi,hit⟩ := all x hx
      rw [← show f x i = μ x by simp [f,hit]]
      exact single_le_sum (fun j _ => nn x j) hi
    _ = ∑ i ∈ A, ∑ x ∈ E, f x i := sum_comm
    _ ≤ _ := by
      refine sum_le_sum (fun i _ => ?_)
      simp only [f, ← sum_filter]
      exact sum_le_sum_of_subset_of_nonneg (fun x h => (mem_filter.mp h).2)
        (fun x _ _ => hn x)

structure Law where
  L : ℝ
  Q : ℝ
  θ : ℝ
  stop : ℕ
  reward : 1 ≤ L
  choices : 1 ≤ Q
  rare : 2*L*θ ≤ 1

namespace Law
variable (D : Law)

def cost (r a : ℕ) : ℝ := (4*D.Q)^r * D.L^a
/-- Arguments are remaining equations, discovered ones, scan factor,
unmodified weight and probability of admitting a successful path. -/
def Paid (r a : ℕ) (b w p : ℝ) : Prop :=
  D.L^D.stop * p ≤ D.cost r a * (b*w)

theorem base : 1 ≤ 4*D.Q := by linarith [D.choices]
theorem positive (r a : ℕ) : 0 ≤ D.cost r a :=
  mul_nonneg (pow_nonneg (le_trans zero_le_one D.base) _)
    (pow_nonneg (le_trans zero_le_one D.reward) _)

variable {r a : ℕ} {p b w : ℝ}

theorem leaf (done : D.stop ≤ a) (mode : 1 ≤ b) (prob : 0 ≤ p) (upper : p ≤ w) :
    D.Paid r a b w p := by
  have pr : D.L^D.stop ≤ D.cost r a := by
    have nz : 0 ≤ D.L^a := pow_nonneg (le_trans zero_le_one D.reward) _
    exact (pow_le_pow_right₀ D.reward done).trans
      (le_mul_of_one_le_left nz (one_le_pow₀ D.base))
  exact mul_le_mul pr (upper.trans (le_mul_of_one_le_left (prob.trans upper) mode))
    prob (D.positive r a)

theorem fail (mode : 0 ≤ b) (pos : 0 ≤ w) :
    D.Paid r a b w 0 := by
  unfold Paid
  rw [mul_zero]
  exact mul_nonneg (D.positive r a) (mul_nonneg mode pos)

theorem scale {h : ℝ} (A : Finset I) (u v : I → ℝ)
    (bound : ∀ i ∈ A, h * u i ≤ v i)
    (nonneg : 0 ≤ h) (sub : p ≤ ∑ i ∈ A, u i) :
    h * p ≤ ∑ i ∈ A, v i := by
  apply (mul_le_mul_of_nonneg_left sub nonneg).trans
  rw [mul_sum]
  exact sum_le_sum bound

theorem mult : 0 ≤ D.L ^ D.stop := pow_nonneg (le_trans zero_le_one D.reward) _

/-- Freeze the unexposed coordinates of a completed block. The good
event bound need not be uniform over its possible completions. -/
theorem reveal (A : Finset I) (u v : I → ℝ) (mode : 0 ≤ b)
    (bound : ∀ i ∈ A, D.Paid r a b (v i) (u i))
    (sub : p ≤ ∑ i ∈ A, u i) (budget : ∑ i ∈ A, v i ≤ w) :
    D.Paid r a b w p := by
  unfold Paid at *
  apply (scale A u (fun i => D.cost r a * (b * v i)) bound D.mult sub).trans
  rw [← mul_sum,← mul_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left budget mode)
    (D.positive r a)

theorem endScan (done : D.Paid r a 1 w p) (pos : 0 ≤ w) :
    D.Paid r a 2 w p := by
  exact le_trans done (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) pos) (D.positive r a))

/-- Scan the next coefficient. Taking a pivot stops the scan and
observing a one multiplies the weight by θ and continues. -/
theorem scan {p₀ p₁ : ℝ} (pos : 0 ≤ w) (sub : p ≤ p₀ + p₁)
    (pivot : D.Paid r a 1 w p₀) (one : D.Paid r (a+1) 2 (D.θ*w) p₁) :
    D.Paid r a 2 w p := by
  unfold Paid at *
  apply (mul_le_mul_of_nonneg_left sub D.mult).trans
  rw [mul_add]
  apply (add_le_add pivot one).trans
  rw [show D.cost r (a+1) = D.cost r a * D.L by unfold cost; rw [pow_succ,mul_assoc]]
  have aux := mul_le_mul_of_nonneg_left D.rare (mul_nonneg (D.positive r a) pos)
  linarith only [aux]

/-- One branching point. Each offered equation has one scan child.
The terms may have different lengths but charge one θ per position. -/
theorem fork {J : Type*} (E : Finset I) (T : Finset J)
    (q : I → ℝ) (t : J → ℝ) (j : J → ℕ)
    (pos : 0 ≤ w) (many : (E.card : ℝ) ≤ D.Q)
    (small : 2 * ∑ i ∈ T, (D.L * D.θ)^(j i) ≤ 1)
    (equations : ∀ i ∈ E, ∃ d, r = d+1 ∧ D.Paid d a 2 w (q i))
    (terms : ∀ i ∈ T, D.Paid r (a+j i) 1 (D.θ^(j i) * w) (t i))
    (sub : p ≤ (∑ i ∈ E, q i) + ∑ i ∈ T, t i) :
    D.Paid r a 1 w p := by
  have cw := mul_nonneg (D.positive r a) pos
  have eq : 2 * (D.L^D.stop * ∑ i ∈ E, q i) ≤ D.cost r a * w := by
    have each (i : I) (hi : i ∈ E) :
        D.Q * (2*(D.L^D.stop*q i)) ≤ D.cost r a * w := by
      obtain ⟨d,hd,bd⟩ := equations i hi
      rw [hd]
      have eq := mul_le_mul_of_nonneg_left bd (le_trans zero_le_one D.choices)
      unfold cost at *
      rw [pow_succ]
      linarith only [eq]
    have tot := sum_le_sum each
    rw [← mul_sum,← mul_sum,← mul_sum, sum_const, nsmul_eq_mul] at tot
    exact le_of_mul_le_mul_left
      (tot.trans (mul_le_mul_of_nonneg_right many cw)) (lt_of_lt_of_le zero_lt_one D.choices)
  have ter : 2 * (D.L^D.stop * ∑ i ∈ T, t i) ≤ D.cost r a * w := by
    have each (i : J) (hi : i ∈ T) :
        D.L^D.stop * t i ≤ D.cost r a * w * (D.L*D.θ)^(j i) := by
      apply (terms i hi).trans
      unfold cost
      rw [pow_add,mul_pow]
      exact le_of_eq (by ring)
    have tot := sum_le_sum each
    rw [← mul_sum, ← mul_sum] at tot
    apply (mul_le_mul_of_nonneg_left tot (by norm_num : (0:ℝ) ≤ 2)).trans
    linarith only [mul_le_mul_of_nonneg_left small cw]
  unfold Paid
  apply (mul_le_mul_of_nonneg_left sub D.mult).trans
  rw [mul_add]
  linarith only [eq, ter]

theorem root (ok : D.Paid r 0 1 1 p) :
    D.L^D.stop * p ≤ (4*D.Q)^r := by simpa [Paid,cost] using ok

end Law
end FreshOnes

#print axioms FreshOnes.cover
#print axioms FreshOnes.Law.reveal
#print axioms FreshOnes.Law.scan
#print axioms FreshOnes.Law.fork
#print axioms FreshOnes.Law.root
