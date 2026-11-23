import PhysicalPnp.RationalNegativeDirection
import Mathlib.Algebra.Polynomial.ofFn
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! A rational matrix formed from the first energy moments detects a
polynomial filter supported sufficiently strongly on energy zero. The test
is executable and searches the full coefficient space at the chosen degree. -/

namespace PhysicalPnp.FilteredEnergyTrace

open RationalNegativeDirection (Mat Vec quad)
open scoped Polynomial

def value (c : Vec k) (u : ℕ) : ℚ := ∑ i, c i*(u:ℚ)^i.val

def weight (c : Vec k) (u : ℕ) : ℚ := (1-(u:ℚ))*(value c u)^2

theorem weight_nonpos (c : Vec k) (u : ℕ) (positive : 0<u) : weight c u ≤ 0 := by
  apply mul_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
  exact sub_nonpos.mpr (by exact_mod_cast positive)

def matrix (d : ℕ) (moment : ℕ → ℚ) : Mat (d+1) :=
  fun i j => moment (i.val+j.val+1) - moment (i.val+j.val)

theorem symmetric (d : ℕ) (moment : ℕ → ℚ) : RationalNegativeDirection.Symmetric (matrix d moment) :=
  fun i j => by simp only [matrix,Nat.add_comm i.val j.val]

theorem point (d : ℕ) (c : Vec (d+1)) (u : ℕ) :
    quad (matrix d (fun j => (u:ℚ)^j)) c = -weight c u := by
  unfold quad matrix weight value
  rw [pow_two]
  simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_neg_distrib,pow_add,pow_one]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem sum_forms [Fintype X] (forms : X → Mat n) (v : Vec n) :
    quad (fun i j => ∑ x,forms x i j) v = ∑ x,quad (forms x) v := by
  simp only [quad,Finset.mul_sum,Finset.sum_mul]
  calc
    _ = ∑ i, ∑ x, ∑ j, v i * forms x i j * v j :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

def moment [Fintype X] (energy : X → ℕ) (active : X → Bool) (k : ℕ) : ℚ :=
  ∑ x, if active x then (energy x:ℚ)^k else 0

theorem moment_form [Fintype X] (energy : X → ℕ) (active : X → Bool)
    (d : ℕ) (c : Vec (d+1)) :
    -quad (matrix d (moment energy active)) c =
      ∑ x, if active x then weight c (energy x) else 0 := by
  let term := fun x => matrix d (fun k => if active x then (energy x:ℚ)^k else 0)
  have decompose : matrix d (moment energy active) = fun i j => ∑ x, term x i j := by
    funext i j
    simp only [term,matrix,moment,Finset.sum_sub_distrib]
  rw [decompose,sum_forms,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases hx : active x with
  | true => simpa [term,hx] using congrArg Neg.neg (point d c (energy x))
  | false => simp [term,hx,quad,matrix]

theorem polynomial_value (c : Vec k) (u : ℕ) :
    (Polynomial.ofFn k c).eval (u:ℚ) = value c u := by
  simp only [Polynomial.ofFn_eq_sum_monomial,Polynomial.eval_finset_sum,Polynomial.eval_monomial,value]

theorem coefficient_value (p : ℚ[X]) (d : ℕ) (small : p.natDegree≤d) (u : ℕ) :
    value (Polynomial.toFn (d+1) p) u = p.eval (u:ℚ) := by
  rw [←polynomial_value,Polynomial.ofFn_comp_toFn_eq_id_of_natDegree_lt (by omega)]

/-- This test uses the chosen degree and public moments. It makes no promise
that every satisfiable instance will be recognized at that degree. -/
def filter (d : ℕ) (moments : ℕ → ℚ) : Option (Vec (d+1)) :=
  RationalNegativeDirection.solve (d+1) (RationalNegativeDirection.table (matrix d moments))

theorem filter_exact (d : ℕ) (moments : ℕ → ℚ) :
    (∃ c,filter d moments=some c) ↔ ∃ c,quad (matrix d moments) c<0 := by
  simpa only [filter,RationalNegativeDirection.table_eq] using
    RationalNegativeDirection.exact (matrix d moments) (symmetric d moments)

theorem filter_sound (d : ℕ) (moments : ℕ → ℚ) (c : Vec (d+1)) (found : filter d moments=some c) :
    quad (matrix d moments) c<0 := by
  apply RationalNegativeDirection.returns _ (symmetric d moments)
  simpa only [filter,RationalNegativeDirection.table_eq] using found

end PhysicalPnp.FilteredEnergyTrace
