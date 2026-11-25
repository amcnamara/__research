import PhysicalPnp.WiringBooleanScalar
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Basic

/-! The degree bound for a scalar detecting nonzero binary words over the
field with five elements is sharp for every channel count. Four Boolean
digits fit in one field coefficient because their sum lies between zero and
four. Taking the determinant of multiplication in a degree-`d` extension
combines `d` coefficients into one scalar polynomial of degree at most `d`.
The construction uses a chosen field basis. -/

namespace PhysicalPnp.WiringBooleanScalar

open MvPolynomial

attribute [local instance] prime_five

section NormForm

variable {K : Type*} [Field K] [Algebra Field5 K] {d : ℕ}

private noncomputable def matrix (b : Basis (Fin d) Field5 K) (w : Fin d → Polynomial I) :
    Matrix (Fin d) (Fin d) (Polynomial I) :=
  fun i j => ∑ k, C (Algebra.leftMulMatrix b (b k) i j) * w k

/-- Determinant polynomial for a vector of polynomial coordinates in the supplied field basis. -/
noncomputable def normForm (b : Basis (Fin d) Field5 K) (w : Fin d → Polynomial I) : Polynomial I :=
  (matrix b w).det

theorem eval_normForm (b : Basis (Fin d) Field5 K) (w : Fin d → Polynomial I) (y : I → Field5) :
    eval y (normForm b w) = Algebra.norm Field5 (∑ k, (eval y (w k)) • b k) := by
  rw [normForm, RingHom.map_det, Algebra.norm_eq_matrix_det b]
  congr 1
  ext i j
  simp [matrix, Matrix.map_apply, Matrix.sum_apply, mul_comm]

theorem degree_normForm (b : Basis (Fin d) Field5 K) (w : Fin d → Polynomial I)
    (linear : ∀ k, (w k).totalDegree ≤ 1) : (normForm b w).totalDegree ≤ d := by
  classical
  have entry (i j : Fin d) : ((matrix b w) i j).totalDegree ≤ 1 := by
    apply totalDegree_finsetSum_le
    exact fun k _ => (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using linear k)
  have const_int (z : ℤ) : (z : Polynomial I).totalDegree = 0 := by
    rw [← map_intCast (C : Field5 →+* Polynomial I) z, totalDegree_C]
  rw [normForm, Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro p _
  refine (totalDegree_mul _ _).trans ?_
  rw [const_int, zero_add]
  refine (totalDegree_finset_prod _ _).trans ?_
  calc
    ∑ i : Fin d, ((matrix b w) (p i) i).totalDegree ≤ ∑ _ : Fin d, 1 :=
      Finset.sum_le_sum (fun _ _ => entry _ _)
    _ = d := by simp

end NormForm

private noncomputable def digit (r : ℕ) (g j : ℕ) : Polynomial (Fin r) :=
  if h : 4*g+j < r then X ⟨4*g+j,h⟩ else 0

private def padded (s : Fin r → Bool) (g j : ℕ) : Bool :=
  if h : 4*g+j < r then s ⟨4*g+j,h⟩ else false

private noncomputable def groupSum (r : ℕ) (g : ℕ) : Polynomial (Fin r) :=
  ∑ j : Fin 4, digit r g j.val

private theorem four_zero : ∀ s : Fin 4 → Bool, (∑ j, bit (s j)) = 0 ↔ ∀ j, s j = false := by
  decide

private theorem group_zero (s : Fin r → Bool) (g : ℕ) :
    eval (fun i => bit (s i)) (groupSum r g) = 0 ↔ ∀ j : Fin 4, padded s g j.val = false := by
  have action (j : Fin 4) : eval (fun i => bit (s i)) (digit r g j.val) = bit (padded s g j.val) := by
    by_cases h : 4*g+j.val < r <;> simp [digit, padded, h, bit]
  rw [groupSum, map_sum]
  simpa only [action] using four_zero (fun j => padded s g j.val)

private theorem group_linear (r g : ℕ) : (groupSum r g).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  by_cases h : 4*g+j.val < r
  · rw [digit, dif_pos h, totalDegree_X]
  · rw [digit, dif_neg h, totalDegree_zero]
    decide

private theorem groups_cover {r d : ℕ} (capacity : r ≤ 4*d) (s : Fin r → Bool) :
    (∀ g : Fin d, ∀ j : Fin 4, padded s g.val j.val = false) ↔ ∀ i, s i = false := by
  constructor
  · intro all i
    let g : Fin d := ⟨i.val/4, by have := i.isLt; omega⟩
    let j : Fin 4 := ⟨i.val%4, Nat.mod_lt _ (by decide)⟩
    have eqn : 4*g.val+j.val = i.val := by dsimp [g,j]; omega
    have h := all g j
    simpa [padded, eqn, i.isLt] using h
  · intro all g j
    by_cases h : 4*g.val+j.val < r <;> simp [padded,h,all]

/-- Every integer degree budget meeting the lower bound has an isolating
polynomial, including a constant polynomial on the empty cube. -/
theorem exists_of_capacity (r d : ℕ) (capacity : r ≤ 4*d) :
    ∃ f : Polynomial (Fin r), Isolates f ∧ f.totalDegree ≤ d := by
  classical
  by_cases empty : d = 0
  · subst d
    obtain rfl : r=0 := by omega
    exact ⟨0, fun _ => by simp, by simp⟩
  let K := GaloisField 5 d
  let b : Basis (Fin d) Field5 K := Module.finBasisOfFinrankEq _ _ (GaloisField.finrank 5 empty)
  let w : Fin d → Polynomial (Fin r) := fun k => groupSum r k.val
  refine ⟨normForm b w, ?_, degree_normForm b w (fun k => group_linear r k.val)⟩
  intro s
  rw [eval_normForm, Algebra.norm_eq_zero_iff, ← groups_cover capacity s]
  constructor
  · intro zero_ k
    apply (group_zero s k.val).mp
    exact (Fintype.linearIndependent_iff.mp b.linearIndependent) _ zero_ k
  · intro all
    apply Finset.sum_eq_zero
    intro k _
    rw [show eval (fun i => bit (s i)) (w k) = 0 from (group_zero s k.val).mpr (all k), zero_smul]

/-- The minimum allowable degree is exactly the ceiling of the channel count divided by four. -/
theorem degree_budget (r d : ℕ) :
    (∃ f : Polynomial (Fin r), Isolates f ∧ f.totalDegree ≤ d) ↔ r ≤ 4*d := by
  constructor
  · rintro ⟨f,h,le⟩
    have low := degree_lower f h
    simp only [Fintype.card_fin] at low
    omega
  · exact exists_of_capacity r d

theorem sharp (r : ℕ) : ∃ f : Polynomial (Fin r), Isolates f ∧ f.totalDegree = (r+3)/4 := by
  obtain ⟨f,h,le⟩ := exists_of_capacity r ((r+3)/4) (by omega)
  have low := degree_lower f h
  simp only [Fintype.card_fin] at low
  exact ⟨f,h,by omega⟩

end PhysicalPnp.WiringBooleanScalar
