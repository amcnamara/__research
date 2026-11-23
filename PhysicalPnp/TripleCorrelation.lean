import PhysicalPnp.PhaseDerivative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-! Exact distance from a sum of disjoint cubic triples to quadratic Boolean functions.
The square of the correlation is a sum of shifted autocorrelations. -/

namespace PhysicalPnp.TripleCorrelation

open CubicEncoding

abbrev Block := Fin 3 → Bool
abbrev Cube (m : ℕ) := Fin m × Fin 3 → Bool

def block {m} (x : Cube m) (i : Fin m) : Block := fun j => x (i,j)
def shift {ι : Type*} (x h : ι → Bool) : ι → Bool := fun i => (x i).xor (h i)

def triple (b : Block) := b 0 && (b 1 && b 2)

def signal {m} (x : Cube m) : ℤ := ∏ i, sign (triple (block x i))

def character (a x : Block) : ℤ := ∏ j, sign (a j && x j)

def blockWeight (h a x : Block) : ℤ :=
  sign (triple x) * sign (triple (shift x h)) * character a x

def limit (h : Block) : ℤ := if h = fun _ => false then 8 else 4

/-- All 64 choices of shift and linear character on a single triple. -/
theorem single_bound : ∀ (h a : Block), |∑ x : Block, blockWeight h a x| ≤ limit h := by decide

theorem sum_limit : (∑ h : Block, limit h) = 36 := by decide

theorem sum_triple : (∑ x : Block, sign (triple x)) = 6 := by decide

/-- A finite product of single-block sums evaluated over the flat assignment space. -/
theorem sum_blocks {m} (f : Fin m → Block → ℤ) :
    (∑ x : Cube m, ∏ i, f i (block x i)) = ∏ i, ∑ b, f i b :=
  ((Equiv.curry (Fin m) (Fin 3) Bool).sum_comp (fun x => ∏ i, f i (x i))).trans
    (Fintype.prod_sum f).symm

theorem attainable (m : ℕ) : (∑ x : Cube m, signal x) = 6^m := by
  unfold signal
  rw [sum_blocks (fun _ : Fin m => fun b => sign (triple b))]
  simp [sum_triple]

private def translate {m} (x : Cube m) : Cube m ≃ Cube m :=
  ⟨shift x, shift x, fun h => by funext i; simp [shift], fun h => by funext i; simp [shift]⟩

private theorem square {m} (F : Cube m → ℤ) :
    (∑ x, F x)^2 = ∑ h, ∑ x, F x * F (shift x h) := by
  rw [Finset.sum_comm, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.mul_sum]
  exact congrArg (F x * ·) ((translate x).sum_comp F).symm

/-- The derivative of a quadratic has one constant sign and a product of one-bit signs. -/
def AffineDerivatives {m} (q : Cube m → Bool) : Prop :=
  ∀ h, ∃ (c : Bool) (a : Cube m), ∀ x,
    sign ((q x).xor (q (shift x h))) = sign c * ∏ ij, sign (a ij && x ij)

private theorem sign_abs (b : Bool) : |sign b| = 1 := by cases b <;> decide

private theorem shift_score {m} (q : Cube m → Bool) (deriv : AffineDerivatives q) (h : Cube m) :
    |∑ x : Cube m, (signal x * sign (q x)) * (signal (shift x h) * sign (q (shift x h)))| ≤
      ∏ i, limit (block h i) := by
  obtain ⟨c,a,aff⟩ := deriv h
  have point (x : Cube m) :
      (signal x * sign (q x)) * (signal (shift x h) * sign (q (shift x h))) =
        sign c * ∏ i, blockWeight (block h i) (block a i) (block x i) := by
    rw [mul_mul_mul_comm, ← sign_xor, aff, Fintype.prod_prod_type]
    unfold signal blockWeight character
    simp only [Finset.prod_mul_distrib]
    change _ = sign c * (((∏ i, sign (triple (block x i))) *
      (∏ i, sign (triple (block (shift x h) i)))) * (∏ i, ∏ j, sign (a (i,j) && x (i,j))))
    ring
  simp_rw [point]
  rw [← Finset.mul_sum, sum_blocks, abs_mul, sign_abs, one_mul, Finset.abs_prod]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun i _ => single_bound (block h i) (block a i)

/-- The best possible absolute signed correlation against any phase with affine
first derivatives is $6^m$. The zero phase attains it. -/
theorem correlation_bound {m} (q : Cube m → Bool) (deriv : AffineDerivatives q) :
    |∑ x : Cube m, signal x * sign (q x)| ≤ 6^m := by
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, square]
  calc
    _ ≤ ∑ h : Cube m, ∏ i, limit (block h i) := Finset.sum_le_sum fun h _ =>
      (le_abs_self _).trans (shift_score q deriv h)
    _ = (36:ℤ)^m := by rw [sum_blocks (fun _ : Fin m => limit)]; simp [sum_limit]
    _ = (6^m)^2 := by rw [pow_two, ← mul_pow]; norm_num

theorem quadratic_correlation {m} (q : Phase (Fin m × Fin 3)) (hq : degreeLE q 2) :
    |∑ x : Cube m, signal x * sign (eval q x)| ≤ 6^m :=
  correlation_bound (eval q) (PhaseDerivative.quadratic_derivative q hq)

end PhysicalPnp.TripleCorrelation
