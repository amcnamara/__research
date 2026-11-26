import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.MvPolynomial.Eval

/-! A site chooses one of n labels. Equal choices incur a pair penalty,
and the unary weights are independent matrix entries. The zero-defect
sector is the generic permanent. Interpolation uses exact warm readings.
The circuit specialization below counts variables and constants as gates,
as in Anthropic's November 2026 VP versus VNP theorem. -/

open scoped BigOperators

namespace PhysicalPnp.MatchingPartition

def collisions {n : ℕ} (x : Fin n → Fin n) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ x p.1 = x p.2).card

theorem collisions_zero {n : ℕ} (x : Fin n → Fin n) :
    collisions x = 0 ↔ Function.Injective x := by
  change (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ x p.1 = x p.2).card = 0 ↔ _
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h i j eq
    rcases lt_trichotomy i j with lt | same | gt
    · exact (h (x := (i, j)) (Finset.mem_univ _) ⟨lt, eq⟩).elim
    · exact same
    · exact (h (x := (j, i)) (Finset.mem_univ _) ⟨gt, eq.symm⟩).elim
  · intro inj p _ bad
    exact bad.1.ne (inj bad.2)

noncomputable def asPerm (n : ℕ) :
    {f : Fin n → Fin n // Function.Injective f} ≃ Equiv.Perm (Fin n) where
  toFun f := Equiv.ofBijective f.1 ⟨f.2, Finite.injective_iff_surjective.mp f.2⟩
  invFun e := ⟨e, e.injective⟩
  left_inv _ := rfl
  right_inv _ := Equiv.ext (fun _ => rfl)

noncomputable def partition {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (q : R) : R :=
  ∑ x : Fin n → Fin n, q ^ collisions x * ∏ i, A (x i) i

theorem at_zero {n : ℕ} {R : Type*} [CommSemiring R] (A : Matrix (Fin n) (Fin n) R) :
    partition A 0 = A.permanent := by
  classical
  let weight (x : Fin n → Fin n) := ∏ i, A (x i) i
  let good := Finset.univ.filter (fun f : Fin n → Fin n => Function.Injective f)
  have mem (f) : f ∈ good ↔ Function.Injective f := by simp [good]
  have term (f) : (0 : R) ^ collisions f * weight f = if f ∈ good then weight f else 0 := by
    by_cases inj : Function.Injective f
    · simp [(collisions_zero f).mpr inj, (mem f).mpr inj]
    · have absent : f ∉ good := fun h => inj ((mem f).mp h)
      simp [zero_pow (fun z => inj ((collisions_zero f).mp z)), absent]
  calc
    partition A 0 = ∑ f, if f ∈ good then weight f else 0 :=
      Finset.sum_congr rfl (fun f _ => term f)
    _ = ∑ f ∈ good, weight f := Fintype.sum_extend_by_zero good weight
    _ = ∑ f : {f : Fin n → Fin n // Function.Injective f}, weight f.val :=
      Finset.sum_subtype good mem weight
    _ = A.permanent := Fintype.sum_equiv (asPerm n) _ _ (fun _ => rfl)

theorem symbolic (n : ℕ) (F : Type*) [CommSemiring F] :
    partition (Matrix.of fun j i : Fin n => MvPolynomial.X (j, i) :
      Matrix (Fin n) (Fin n) (MvPolynomial (Fin n × Fin n) F)) 0 =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (σ i, i) := at_zero _

private theorem collision_bound {n : ℕ} (f : Fin n → Fin n) : collisions f ≤ n * n := by
  unfold collisions
  simpa only [Fintype.card_prod, Fintype.card_fin] using (Finset.card_le_univ
    (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ f p.1 = f p.2))

private theorem monomial_at_zero {n r : ℕ} {K : Type*} [Field K] (hr : r ≤ n * n)
    (t : Fin (n * n + 1) → K) (apart : Function.Injective t) :
    (0 : K) ^ r = ∑ j, (Lagrange.basis Finset.univ t j).eval 0 * t j ^ r := by
  have lt : ((Polynomial.X : Polynomial K) ^ r).degree <
      ↑(Finset.univ : Finset (Fin (n * n + 1))).card := by
    rw [Polynomial.degree_X_pow, Finset.card_univ, Fintype.card_fin]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hr)
  have interp := congrArg (Polynomial.eval (0 : K)) (Lagrange.eq_interpolate apart.injOn lt)
  simpa only [Lagrange.interpolate_apply, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm] using interp

/-- Exact interpolation of the permanent, including when the matrix entries are
indeterminates. The nodes lie in the coefficient field. -/
theorem warm_readings {n : ℕ} {K R : Type*} [Field K] [CommSemiring R] (lift : K →+* R)
    (A : Matrix (Fin n) (Fin n) R) (t : Fin (n * n + 1) → K) (apart : Function.Injective t) :
    A.permanent = ∑ j, lift ((Lagrange.basis Finset.univ t j).eval 0) * partition A (lift (t j)) := by
  rw [← at_zero A]
  unfold partition
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul]
  apply congrArg (· * ∏ i, A (f i) i)
  have eq := congrArg lift (monomial_at_zero (collision_bound f) t apart)
  simpa only [map_zero, map_pow, map_sum, map_mul] using eq

/-- Separately relabeling the possible choices preserves every defect count. -/
theorem collisions_relabel {n : ℕ} (labels : Equiv.Perm (Fin n)) (x : Fin n → Fin n) :
    collisions (labels ∘ x) = collisions x := by
  simp [collisions, Function.comp_def]

theorem relabel_readings {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (labels : Equiv.Perm (Fin n)) (q : R) :
    partition (A.submatrix labels id) q = partition A q := by
  let configurations := (Equiv.refl (Fin n)).arrowCongr labels
  apply Fintype.sum_equiv configurations
  intro x
  change (q ^ collisions x * ∏ i, A (labels (x i)) i) =
    q ^ collisions (labels ∘ x) * ∏ i, A (labels (x i)) i
  rw [collisions_relabel]

abbrev Entry (n : ℕ) := Fin n × Fin n

/-- The distinguished variable `none` is the defect weight. -/
noncomputable def joint (n : ℕ) (F : Type*) [CommSemiring F] :
    MvPolynomial (Option (Entry n)) F :=
  partition (Matrix.of fun j i => MvPolynomial.X (some (j, i))) (MvPolynomial.X none)

noncomputable def permanent (n : ℕ) (F : Type*) [CommSemiring F] : MvPolynomial (Entry n) F :=
  ∑ σ : Equiv.Perm (Fin n), ∏ i, MvPolynomial.X (σ i, i)

/-- The warm interpolation identity with all adjacency entries still symbolic. -/
theorem warm_symbolic {n : ℕ} {K : Type*} [Field K]
    (t : Fin (n * n + 1) → K) (apart : Function.Injective t) :
    permanent n K = ∑ j, MvPolynomial.C ((Lagrange.basis Finset.univ t j).eval 0) *
      partition (Matrix.of fun a b : Fin n => MvPolynomial.X (a, b)) (MvPolynomial.C (t j)) :=
  warm_readings MvPolynomial.C (Matrix.of fun a b : Fin n =>
    (MvPolynomial.X (a, b) : MvPolynomial (Entry n) K)) t apart

noncomputable def specialize {n : ℕ} {F : Type*} [CommSemiring F] :
    MvPolynomial (Option (Entry n)) F →+* MvPolynomial (Entry n) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun v => v.elim 0 MvPolynomial.X)

theorem specialize_joint (n : ℕ) (F : Type*) [CommSemiring F] :
    specialize (joint n F) = permanent n F := by
  unfold permanent
  rw [← symbolic n F]
  simp [joint, partition, specialize, Matrix.of_apply]

/-- A size-s straight-line arithmetic program. The gate predicate is
definitionally the released Statement.Computes predicate when unfolded. -/
def Gate {ι F : Type*} [CommSemiring F] (register : ℕ → MvPolynomial ι F) (k : ℕ) : Prop :=
  (∃ i, register k = MvPolynomial.X i) ∨ (∃ c, register k = MvPolynomial.C c) ∨
  (∃ i < k, ∃ j < k, register k = register i + register j) ∨
  (∃ i < k, ∃ j < k, register k = register i * register j)

def Computes {ι F : Type*} [CommSemiring F] (p : MvPolynomial ι F) (s : ℕ) : Prop :=
  ∃ register, (∀ k < s, Gate register k) ∧ ∃ k < s, register k = p

/-- A gate naming the defect variable becomes the constant zero. Every gate
keeps its original register index, including the output. -/
theorem specialize_circuit {n s : ℕ} {F : Type*} [CommSemiring F] :
    Computes (joint n F) s → Computes (permanent n F) s := by
  rintro ⟨reg, steps, k, last, out⟩
  refine ⟨specialize ∘ reg, ?_, k, last, ?_⟩
  · intro j hj
    rcases steps j hj with ⟨v, h⟩ | ⟨c, h⟩ | ⟨a, ha, b, hb, h⟩ | ⟨a, ha, b, hb, h⟩
    · cases v with
      | none => exact Or.inr (Or.inl ⟨0, by simp [Function.comp_def, h, specialize]⟩)
      | some i => exact Or.inl ⟨i, by simp [Function.comp_def, h, specialize]⟩
    · exact Or.inr (Or.inl ⟨c, by simp [Function.comp_def, h, specialize]⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, by simp [Function.comp_def, h]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨a, ha, b, hb, by simp [Function.comp_def, h]⟩))
  · simpa only [Function.comp_apply, out] using specialize_joint n F

end PhysicalPnp.MatchingPartition
