import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
Price a determinant deduction after one polar pivot. A replacement
column and every starting column are affine. With replacement coefficients of degree at most b
and errors of degree at most 1+b, a size k minor needs k+b by replacing
one column at a time and reusing the reduced determinants. The star
argument uses b=2. A direct product uses b=1.
-/

namespace PricingMixedPolarMinors

open Finset Matrix

structure Budget (R : Type) [CommRing R] where
  deg : ℕ → AddSubgroup R
  one : (1 : R) ∈ deg 0
  costs : ∀ {i j : ℕ} {u v : R}, u ∈ deg i → v ∈ deg j → u * v ∈ deg (i+j)
  lines : AddSubgroup R
  cap : ℕ
  step : ∀ {i j : ℕ} {u v : R}, u ∈ deg i → v ∈ deg j →
    v ∈ lines → i+j ≤ cap → u * v ∈ lines

variable {R : Type} [CommRing R] {I J : Type} [Fintype I] [DecidableEq I]
  (B : Budget R)

omit [Fintype I] in
theorem costProd (s : Finset I) (f : I → R) (h : ∀ i ∈ s, f i ∈ B.deg 1) :
    ∏ i ∈ s, f i ∈ B.deg s.card := by
  induction s using Finset.induction_on with
  | empty => simpa using B.one
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_not_mem ha, Nat.add_comm]
    exact B.costs (h a (mem_insert_self _ _)) (ih fun i hi => h _ (mem_insert_of_mem hi))

theorem signed (P : AddSubgroup R) {v : R} (h : v ∈ P) (e : ℤˣ) : e • v ∈ P := by
  rcases Int.units_eq_one_or e with rfl | rfl
  · simpa using h
  · simpa [Units.smul_def] using P.neg_mem h

theorem costDet (A : Matrix I I R) (h : ∀ i j, A i j ∈ B.deg 1) :
    A.det ∈ B.deg (Fintype.card I) := by
  rw [Matrix.det_apply]
  apply AddSubgroup.sum_mem
  intro σ _
  exact signed _ (costProd B univ _ (fun i _ => h (σ i) i)) _

variable {b : ℕ}

theorem errorDet (A : Matrix I I R) (h : ∀ i j, A i j ∈ B.deg 1)
    (p : I) (w : I → R) (hw : ∀ i, w i ∈ B.deg (1+b) ∧ w i ∈ B.lines)
    (cap : Fintype.card I + b ≤ B.cap) :
    (A.updateCol p w).det ∈ B.lines := by
  rw [Matrix.det_apply]
  apply AddSubgroup.sum_mem
  intro σ _
  apply signed
  rw [← Finset.prod_erase_mul _ _ (mem_univ p)]
  have count : (univ.erase p).card+(1+b) ≤ B.cap := by
    have k := Finset.card_erase_add_one (mem_univ p)
    rw [Finset.card_univ] at k
    omega
  apply B.step _ _ _ count
  · apply costProd
    intro i hi
    simpa [(mem_erase.mp hi).1] using h (σ i) i
  · simpa using (hw (σ p)).1
  · simpa using (hw (σ p)).2

/-- Replace one chosen column modulo a derived error. For every
starting column one needs the earlier minor with just that choice. -/
theorem replaceAt [Fintype J]
    (A : Matrix I I R) (h : ∀ i j, A i j ∈ B.deg 1)
    (p : I) (T : J → I → R) (hT : ∀ j i, T j i ∈ B.deg 1)
    (earlier : ∀ j, (A.updateCol p (T j)).det ∈ B.lines)
    (c : J → R) (hc : ∀ j, c j ∈ B.deg b)
    (w : I → R) (hw : ∀ i, w i ∈ B.deg (1+b) ∧ w i ∈ B.lines)
    (expr : (fun i => A i p) = w + ∑ j, c j • T j)
    (cap : Fintype.card I + b ≤ B.cap) : A.det ∈ B.lines := by
  classical
  have ok (s : Finset J) : (A.updateCol p (∑ j ∈ s, c j • T j)).det ∈ B.lines := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, Matrix.det_eq_zero_of_column_eq_zero p]
      · exact B.lines.zero_mem
      · intro i
        simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Matrix.det_updateCol_add, Matrix.det_updateCol_smul]
      refine B.lines.add_mem (B.step (hc j) (costDet B _ ?_) (earlier j) ?_) ih
      · intro i l
        by_cases e : l = p
        · simpa [e] using hT j i
        · simpa [e] using h i l
      · omega
  have e := A.updateCol_eq_self p
  rw [expr] at e
  have f := B.lines.add_mem (errorDet B A h p w hw cap) (ok univ)
  rwa [← Matrix.det_updateCol_add, e] at f

/-- Every starting minor vanishes. The columns of A have representations
with degree-b coefficients up to certified degree-(1+b) errors. -/
theorem replaceAll [Fintype J]
    (T : J → I → R) (hT : ∀ j i, T j i ∈ B.deg 1)
    (rank : ∀ A : Matrix I I R, (∀ p, ∃ j, (fun i => A i p) = T j) → A.det = 0)
    (A : Matrix I I R) (h : ∀ i j, A i j ∈ B.deg 1)
    (c : I → J → R) (hc : ∀ p j, c p j ∈ B.deg b)
    (w : I → I → R) (hw : ∀ p i, w p i ∈ B.deg (1+b) ∧ w p i ∈ B.lines)
    (expr : ∀ p, (fun i => A i p) = w p + ∑ j, c p j • T j)
    (cap : Fintype.card I + b ≤ B.cap) : A.det ∈ B.lines := by
  classical
  have change (s : Finset I) (M : Matrix I I R)
      (inside : ∀ p ∈ s, (fun i => M i p) = fun i => A i p)
      (outside : ∀ p ∉ s, ∃ j, (fun i => M i p) = T j) : M.det ∈ B.lines := by
    induction s using Finset.induction_on generalizing M with
    | empty =>
      rw [rank M (fun p => outside p (by simp))]
      exact B.lines.zero_mem
    | @insert p s hp ih =>
      have hm (i l : I) : M i l ∈ B.deg 1 := by
        by_cases e : l ∈ insert p s
        · exact (congrFun (inside l e) i).symm ▸ h i l
        · obtain ⟨j,hj⟩ := outside l e
          exact (congrFun hj i).symm ▸ hT j i
      apply replaceAt B M hm p T hT _ (c p) (hc p) (w p) (hw p)
        ((inside p (mem_insert_self _ _)).trans (expr p)) cap
      intro j
      apply ih
      · intro l hl
        have ne : l ≠ p := fun e => hp (e ▸ hl)
        simpa [ne] using inside l (mem_insert_of_mem hl)
      · intro l hl
        by_cases e : l = p
        · exact ⟨j, by simp [e]⟩
        · simpa [e] using outside l (by simp [e,hl])
  exact change univ A (fun _ _ => rfl) (by simp)

#print axioms replaceAll
end PricingMixedPolarMinors
