import PhysicalPnp.WiringProjectiveLift
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Commutative moments of degree at most two obtained from rational matrix
projections. The normalized trace gives one symmetric table for every pair
of data wires, including wires in different junctions. Its Gram matrix is
positive semidefinite, and each of the four binary pair probabilities is
nonnegative. -/
namespace PhysicalPnp.WiringProjective.Moments
open SharingCircle (Order)
open WiringNinePhase (Affine)
abbrev Mat := Matrix (Fin 4) (Fin 4) ℚ

def dot (P Q : Mat) := Matrix.trace (P.transpose*Q)/4

theorem entry_sum (P Q : Mat) : dot P Q=(∑i,∑j,P j i*Q j i)/4 := rfl

theorem nonneg (P : Mat) : 0≤dot P P := by
  rw [entry_sum]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg _) (by norm_num)

theorem symmetric (P Q : Mat) : dot P Q=dot Q P := by
  simp only [entry_sum,mul_comm]

theorem add_right (P Q U : Mat) : dot P (Q+U)=dot P Q+dot P U := by
  simp only [dot,mul_add,Matrix.trace_add,add_div]

theorem sub_right (P Q U : Mat) : dot P (Q-U)=dot P Q-dot P U := by
  simp only [dot,mul_sub,Matrix.trace_sub,sub_div]

theorem transpose_of {P : Mat} (h : IsProjection P) : P.transpose=P := by
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using h.2

theorem boolean_moment {P : Mat} (h : IsProjection P) : dot P P=dot 1 P := by
  simp only [dot,transpose_of h,h.1,Matrix.transpose_one,one_mul]

theorem unit_norm : dot 1 1=1 := by norm_num [dot,Matrix.trace_one]

theorem projection_pair {P Q : Mat} (a : IsProjection P) (b : IsProjection Q) : 0≤dot P Q := by
  have h := nonneg (P*Q)
  simp only [dot,Matrix.transpose_mul,transpose_of a,transpose_of b] at h ⊢
  have tr : Matrix.trace (Q*P*(P*Q))=Matrix.trace (P*Q) := by
    rw [show Q*P*(P*Q)=Q*(P*P)*Q by simp only [mul_assoc],a.1,Matrix.trace_mul_cycle,
      b.1,Matrix.trace_mul_comm]
  rwa [tr] at h

/-- A linear form squared evaluates to the squared Frobenius norm of a
linear combination of the sixteen explicit matrix-entry columns. -/
theorem gram_nonneg {I : Type*} [Fintype I] (B : I→Mat) (z : I→ℚ) :
    0≤∑i,∑j,z i*dot (B i) (B j)*z j := by
  let v (a b : Fin 4) := ∑i,z i*B i a b
  have gram : (∑i,∑j,z i*dot (B i) (B j)*z j)=(∑b,∑a,v a b*v a b)/4 := by
    simp only [entry_sum,mul_div_assoc',div_mul_eq_mul_div,←Finset.sum_div,
      Finset.mul_sum,Finset.sum_mul,v]
    congr 1
    calc (∑i,∑j,∑b,∑a,z i*(B i a b*B j a b)*z j) =
        ∑b,∑a,∑i,∑j,z i*(B i a b*B j a b)*z j := by
          conv_lhs => enter [2,i]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro b _
          conv_lhs => enter [2,i]; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
         _ = _ := by
           apply Finset.sum_congr rfl;intro b _
           apply Finset.sum_congr rfl;intro a _
           apply Finset.sum_congr rfl;intro i _
           apply Finset.sum_congr rfl;intro j _
           ring
  rw [gram]
  exact div_nonneg (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun a _ => mul_self_nonneg _) (by norm_num)

/-- The empty index denotes the constant monomial. -/
def data (P : Fin n→Mat) : Option (Fin n)→Mat := fun i=>i.elim 1 P

structure Witness (e p : Order n) where
  M : Option (Fin n)→Option (Fin n)→ℚ
  norm : M none none=1
  symm : ∀i j,M i j=M j i
  diagonal : ∀i,M (some i) (some i)=M none (some i)
  row : ∀i k,M k (some i)+M k (some (e i))+M k (some (p i))=M k none
  positive : ∀z : Option (Fin n)→ℚ,0≤∑i,∑j,z i*M i j*z j
  pairs : ∀i j,0≤M (some i) (some j) ∧
    M (some i) (some j)≤M none (some i) ∧ M (some i) (some j)≤M none (some j) ∧
    0≤1-M none (some i)-M none (some j)+M (some i) (some j)

def of_projectors (e p : Order n) (P : Fin n→Mat) (proj : ∀i,IsProjection (P i))
    (rows : Affine Mat e p P) : Witness e p where
  M i j := dot (data P i) (data P j)
  norm := unit_norm
  symm _ _ := symmetric _ _
  diagonal i := boolean_moment (proj i)
  row i k := by
    change dot _ (P i)+dot _ (P (e i))+dot _ (P (p i))=dot _ 1
    rw [←add_right,←add_right,rows i]
  positive := gram_nonneg (data P)
  pairs i j := by
    change 0≤dot (P i) (P j) ∧ dot (P i) (P j)≤dot 1 (P i) ∧
      dot (P i) (P j)≤dot 1 (P j) ∧ 0≤1-dot 1 (P i)-dot 1 (P j)+dot (P i) (P j)
    have a := projection_pair (proj i) (complement (proj j))
    have b := projection_pair (proj j) (complement (proj i))
    have c := projection_pair (complement (proj i)) (complement (proj j))
    rw [sub_right,symmetric (P i) 1] at a
    rw [sub_right,symmetric (P j) 1,symmetric (P j) (P i)] at b
    rw [sub_right,symmetric (1-P i) 1,sub_right,unit_norm,symmetric (1-P i) (P j),sub_right,
      symmetric (P j) 1,symmetric (P j) (P i)] at c
    exact ⟨projection_pair (proj i) (proj j),by linarith,by linarith,by linarith⟩

end PhysicalPnp.WiringProjective.Moments
